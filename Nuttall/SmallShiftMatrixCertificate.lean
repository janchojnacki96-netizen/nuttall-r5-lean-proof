import Nuttall.SmallShiftInterval
import Nuttall.ShiftCoefficientFormula
import Nuttall.ShiftCriticalSplit
import Nuttall.RealMatrixSymmetricMargin
import Nuttall.ShiftMatrixEnvelope

namespace Nuttall

open W5
open scoped BigOperators Matrix.Norms.L2Operator
open SmallShiftInterval (Box Contains point ratio inverseSqrt)

namespace SmallShiftMatrix

abbrev Rows := Array (Array Box)

def rows (k : ℕ) (f : ℕ → ℕ → Box) : Rows :=
  Array.ofFn fun i : Fin k => Array.ofFn fun j : Fin k => f i.val j.val

def entry (A : Rows) (i j : ℕ) : Box :=
  ((A[i]?.getD #[])[j]?).getD (point 0)

theorem entry_rows {k i j : ℕ} (hi : i < k) (hj : j < k) (f : ℕ → ℕ → Box) :
    entry (rows k f) i j = f i j := by
  simp [entry, rows, hi, hj]

private def powerAt (P : Array Box) (n : ℕ) : Box := P[n]?.getD (point 0)

/-- Build all powers in order, with one multiplication per entry. -/
private def powerTable : ℕ → Box → Array Box
  | 0, _ => #[point 1]
  | M+1, a =>
    let P := powerTable M a
    P.push (SmallShiftInterval.mul (powerAt P M) a)

private theorem powerTable_size (M : ℕ) (a : Box) : (powerTable M a).size = M+1 := by
  induction M with
  | zero => rfl
  | succ M ih => simp only [powerTable, Array.size_push, ih]

private theorem powerTable_getElem? {M n : ℕ} (hn : n ≤ M) (a : Box) :
    (powerTable M a)[n]? = some (SmallShiftInterval.pow a n) := by
  induction M generalizing n with
  | zero =>
    have h : n=0 := by omega
    subst n
    rfl
  | succ M ih =>
    by_cases h : n ≤ M
    · have hlt : n < (powerTable M a).size := by rw [powerTable_size]; omega
      rw [powerTable, Array.getElem?_push_lt hlt]
      simpa only [Array.getElem?_eq_getElem hlt] using ih h
    · have hn' : n=M+1 := by omega
      subst n
      simp only [powerTable, Array.getElem?_push, powerTable_size, ite_true, powerAt]
      rw [ih le_rfl]
      rfl

private theorem powerAt_contains {M n : ℕ} (hn : n ≤ M) {a : Box} {x : ℝ}
    (hx : Contains a x) : Contains (powerAt (powerTable M a) n) (x^n) := by
  rw [powerAt, powerTable_getElem? hn]
  exact SmallShiftInterval.pow_contains hx n

private def coefficients (M k : ℕ) (d : Box) : Rows :=
  let a := powerTable M ((point 1).sub d)
  let b := powerTable M d
  let e := powerTable M ((point 1).add d).neg
  rows k (fun i j =>
    SmallShiftInterval.scaleNat
      (SmallShiftInterval.sum (Finset.HasAntidiagonal.antidiagonal j) (fun l : ℕ × ℕ =>
        SmallShiftInterval.mul
          (SmallShiftInterval.scaleNat (SmallShiftInterval.mul (powerAt b (i-l.1)) (powerAt e l.1))
            (i.choose l.1))
          (SmallShiftInterval.scaleNat (SmallShiftInterval.mul (powerAt a (M-i-l.2)) (powerAt b l.2))
            ((M-i).choose l.2)))) (M.choose i))

private theorem coefficients_contains {M k i j : ℕ}
    (hk : k ≤ M+1) (hi : i < k) (hj : j < k)
    {D : Box} {d : ℝ} (hd : Contains D d) :
    Contains (entry (coefficients M k D) i j)
      (bilinearCoeff M (1-d) d d (-(1+d)) i j) := by
  have hone : Contains (point 1) (1:ℝ) := by
    simpa only [Int.cast_one] using SmallShiftInterval.point_contains 1
  unfold coefficients
  dsimp only
  rw [entry_rows hi hj, bilinearCoeff_eq_chooseSum]
  rw [mul_comm (M.choose i:ℝ)]
  apply SmallShiftInterval.scaleNat_contains
  apply SmallShiftInterval.sum_contains
  intro l hl
  have hl' : l.1+l.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hl
  exact SmallShiftInterval.mul_contains
    (SmallShiftInterval.scaleNat_contains
      (SmallShiftInterval.mul_contains
        (powerAt_contains (by omega) hd)
        (powerAt_contains (by omega) (SmallShiftInterval.neg_contains
          (SmallShiftInterval.add_contains hone hd)))) (i.choose l.1))
    (SmallShiftInterval.scaleNat_contains
      (SmallShiftInterval.mul_contains
        (powerAt_contains (by omega) (SmallShiftInterval.sub_contains hone hd))
        (powerAt_contains (by omega) hd)) ((M-i).choose l.2))

/-- An executable interval enclosure for the raw shift coefficients and final
normalization. A backend is independent of the matrix bookkeeping. -/
structure Backend where
  raw : ℕ → ℕ → Box → Rows
  weight : Box → ℕ → Box
  raw_sound : ∀ {M q i j}, q ≤ M+1 → i < q → j < q →
    ∀ {D d}, Contains D d → Contains (entry (raw M q D) i j)
      (bilinearCoeff M (1-d) d d (-(1+d)) i j)
  weight_sound : ∀ {A n a}, Contains A a → 0 < n →
    Contains (weight A n) (a*(1/Real.sqrt (n:ℝ)))

def intervalBackend : Backend where
  raw := coefficients
  weight := fun x n => SmallShiftInterval.mul x (inverseSqrt n)
  raw_sound := coefficients_contains
  weight_sound := fun ha hn => SmallShiftInterval.mul_contains ha (SmallShiftInterval.inverseSqrt_contains hn)

private def weightedRows (B : Backend) (M k n : ℕ) (u d : Box) : Rows :=
  let P := entry (B.raw M k d)
  let step := SmallShiftInterval.mul u (ratio 1 (M+1))
  let diag := (point 1).add d
  rows k (fun i j =>
    let p := P i j
    let s := (SmallShiftInterval.sum (Finset.range (i+1)) (fun l => P (i-l) j)).add
      (SmallShiftInterval.sum (Finset.range (j+1)) (fun l => P i (j-l)))
    let v := s.sub (SmallShiftInterval.mul diag p)
    B.weight (p.sub (SmallShiftInterval.mul step v)) (n*M.choose i*M.choose j))

private theorem weightedRows_contains (B : Backend) {M k q n : ℕ} (hq : q ≤ M+1) (hk : k ≤ q) (hn : 0 < n)
    (i j : Fin k) {U D : Box} {u d : ℝ} (hu : Contains U u) (hd : Contains D d) :
    Contains (entry (weightedRows B M q n U D) i.val j.val)
      ((Real.sqrt (n:ℝ))⁻¹ * correctedShiftCore M k u d i j) := by
  let P a b := bilinearCoeff M (1-d) d d (-(1+d)) a b
  let A := entry (B.raw M q D)
  have hp (a b : ℕ) (ha : a < q) (hb : b < q) : Contains (A a b) (P a b) :=
    B.raw_sound hq ha hb hd
  have hiq := i.isLt.trans_le hk
  have hjq := j.isLt.trans_le hk
  have hoi := SmallShiftInterval.sum_contains (s := Finset.range (i.val+1))
    (fun l _ => hp (i.val-l) j.val (by have := i.isLt; omega) hjq)
  have hoj := SmallShiftInterval.sum_contains (s := Finset.range (j.val+1))
    (fun l _ => hp i.val (j.val-l) hiq (by have := j.isLt; omega))
  have hOne : Contains (point 1) (1:ℝ) := by
    simpa only [Int.cast_one] using SmallShiftInterval.point_contains 1
  have hpij := hp i.val j.val hiq hjq
  have hv := SmallShiftInterval.sub_contains (SmallShiftInterval.add_contains hoi hoj)
    (SmallShiftInterval.mul_contains (SmallShiftInterval.add_contains hOne hd) hpij)
  have hstep : Contains (SmallShiftInterval.mul U (ratio 1 (M+1))) (u/((M:ℝ)+1)) := by
    rw [div_eq_mul_one_div u]
    simpa only [Nat.cast_one, Nat.cast_add] using
      SmallShiftInterval.mul_contains hu (SmallShiftInterval.ratio_contains 1 (M+1))
  have hi := Nat.choose_pos (by have := i.isLt; omega : i.val ≤ M)
  have hj := Nat.choose_pos (by have := j.isLt; omega : j.val ≤ M)
  have h := B.weight_sound
    (SmallShiftInterval.sub_contains hpij (SmallShiftInterval.mul_contains hstep hv))
    (Nat.mul_pos (Nat.mul_pos hn hi) hj)
  have hnorm : Real.sqrt ((n*M.choose i.val*M.choose j.val:ℕ):ℝ) =
      Real.sqrt (n:ℝ) * Real.sqrt ((M.choose i.val:ℝ)*M.choose j.val) := by
    push_cast
    rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
  unfold weightedRows
  dsimp only
  rw [entry_rows hiq hjq, correctedShiftCore_apply_chooseSums (hk.trans hq)]
  dsimp only
  convert h using 1
  rw [hnorm]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul, P]
  ac_rfl

private def signedEntry (S : Rows) (i j : ℕ) : Box :=
  if j%2=0 then entry S i j else (entry S i j).neg

private def summedRows (B : Backend) (M k K : ℕ) (u : Box) (d : ℕ → Box) : Rows :=
  let terms := Array.ofFn fun n : Fin (K+1) => weightedRows B M k n.val u (d n.val)
  rows k (fun i j => SmallShiftInterval.sum (Finset.Icc 1 K)
    (fun n => entry (terms[n]?.getD #[]) i j))

private theorem summedRows_contains (B : Backend) {M k q K : ℕ} (hq : q ≤ M+1) (hk : k ≤ q)
    (i j : Fin k) {U : Box} {D : ℕ → Box} {u : ℝ}
    (hK : K = lastActiveTheta u) (hu : Contains U u)
    (hd : ∀ n ∈ Finset.Icc 1 K, Contains (D n) (thetaKnot n/u)) :
    Contains (entry (summedRows B M q K U D) i.val j.val) (summedCorrectedShiftCore M k u i j) := by
  unfold summedRows
  dsimp only
  rw [entry_rows (i.isLt.trans_le hk) (j.isLt.trans_le hk)]
  simp only [summedCorrectedShiftCore, activeThetaIndices_eq_Icc, ← hK, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  apply SmallShiftInterval.sum_contains
  intro n hn
  have hln := Finset.mem_Icc.mp hn
  have hn' : n < K+1 := by omega
  simpa only [Array.getElem?_ofFn, dite_eq_left hn', Option.getD_some] using
    weightedRows_contains B hq hk (by omega : 0 < n) i j hu (hd n hn)

private theorem signedEntry_contains {k : ℕ} (S : Rows) (B : Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) (hB : Contains (entry S i.val j.val) (B i j)) :
    Contains (signedEntry S i.val j.val) ((B*shiftSignMatrix k) i j) := by
  simp only [shiftSignMatrix, Matrix.mul_diagonal, signedEntry, neg_one_pow_eq_ite, Nat.even_iff]
  by_cases h : j.val%2=0
  · simpa only [ite_eq_left h, mul_one] using hB
  · simpa only [ite_eq_right h, mul_neg_one] using SmallShiftInterval.neg_contains hB

private def marginBox (S : Rows) (i j : ℕ) : Box :=
  (SmallShiftInterval.mul (ratio 1 2) ((signedEntry S i j).add (signedEntry S j i))).sub
    (point (if i=j then 1 else 0))

private theorem marginBox_contains (B : Backend) {M k q K : ℕ} (hq : q ≤ M+1) (hk : k ≤ q)
    (i j : Fin k) {U : Box} {D : ℕ → Box} {u : ℝ}
    (hK : K = lastActiveTheta u) (hu : Contains U u)
    (hd : ∀ n ∈ Finset.Icc 1 K, Contains (D n) (thetaKnot n/u)) :
    Contains (marginBox (summedRows B M q K U D) i.val j.val)
      ((realMatrixSymmetricPart (summedCorrectedShiftCore M k u * shiftSignMatrix k)-1) i j) := by
  unfold marginBox
  simp only [Matrix.sub_apply, realMatrixSymmetricPart, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply]
  apply SmallShiftInterval.sub_contains
  · have hhalf : Contains (ratio 1 2) (1/2:ℝ) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using SmallShiftInterval.ratio_contains 1 2
    exact SmallShiftInterval.mul_contains hhalf (SmallShiftInterval.add_contains
      (signedEntry_contains _ _ i j (summedRows_contains B hq hk i j hK hu hd))
      (signedEntry_contains _ _ j i (summedRows_contains B hq hk j i hK hu hd)))
  · by_cases h : i=j
    · subst j
      simp only [ite_true]
      simpa only [Int.cast_one] using SmallShiftInterval.point_contains 1
    · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp only [ite_eq_right h, ite_eq_right hn]
      simpa only [Int.cast_zero] using SmallShiftInterval.point_contains 0

/-- Numerator of the squared Frobenius bound, at denominator scale squared. -/
def backendScore (B : Backend) (M k K : ℕ) (u : Box) (d : ℕ → Box) : ℕ :=
  let S := summedRows B M k K u d
  ∑ i : Fin k, ∑ j : Fin k, (SmallShiftInterval.absUnits (marginBox S i.val j.val))^2

/-- A score for a leading square of size q also bounds a leading square
of any smaller size k, at the same polynomial degree M. -/
theorem backendScore_sound (B : Backend) {M k q K : ℕ} (hq : q ≤ M+1) (hk : k ≤ q)
    {u : ℝ} {U : Box} {D : ℕ → Box}
    (hK : K = lastActiveTheta u) (hu : Contains U u)
    (hd : ∀ n ∈ Finset.Icc 1 K, Contains (D n) (thetaKnot n/u))
    (hs : backendScore B M q K U D < SmallShiftInterval.scale^2) :
    ‖realMatrixSymmetricPart (summedCorrectedShiftCore M k u * shiftSignMatrix k)-1‖ < 1 := by
  let S := summedRows B M q K U D
  let A := realMatrixSymmetricPart (summedCorrectedShiftCore M k u * shiftSignMatrix k)-1
  let C i j := SmallShiftInterval.absUnits (marginBox S i j)
  let D₀ := (SmallShiftInterval.scale:ℝ)
  have hD₀ : 0 < D₀ := by norm_num [D₀, SmallShiftInterval.scale]
  apply (norm_matrix_le_sqrt_sum_sq A).trans_lt
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).2
  rw [one_pow]
  have hsmall : (∑ i : Fin k, ∑ j : Fin k, (A i j)^2) ≤
      (∑ i : Fin k, ∑ j : Fin k, ((C i.val j.val:ℝ)/D₀)^2) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (SmallShiftInterval.absUnits_contains (marginBox_contains B hq hk i j hK hu hd)) 2
  have hsum (n : ℕ) : (∑ i : Fin n, ∑ j : Fin n, ((C i.val j.val:ℝ)/D₀)^2) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((C i j:ℝ)/D₀)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j : Fin n, ((C i j.val:ℝ)/D₀)^2)]
    exact Finset.sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (fun j => ((C i j:ℝ)/D₀)^2) n)
  have hlarge : (∑ i : Fin k, ∑ j : Fin k, ((C i.val j.val:ℝ)/D₀)^2) ≤
      ∑ i : Fin q, ∑ j : Fin q, ((C i.val j.val:ℝ)/D₀)^2 := by
    rw [hsum k, hsum q]
    refine (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun j _ _ => sq_nonneg _)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun i _ _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have heq : (∑ i : Fin q, ∑ j : Fin q, ((C i.val j.val:ℝ)/D₀)^2) =
      (backendScore B M q K U D:ℝ)/D₀^2 := by
    simp only [backendScore, Nat.cast_sum, Nat.cast_pow, Finset.sum_div, div_pow, C, S]
  exact (hsmall.trans (hlarge.trans_eq heq)).trans_lt
    ((div_lt_one (sq_pos_of_pos hD₀)).2 (by dsimp only [D₀]; exact_mod_cast hs))

/-- Original checker, using termwise interval evaluation. -/
def score := backendScore intervalBackend

theorem score_sound {M k q K : ℕ} (hq : q ≤ M+1) (hk : k ≤ q)
    {u : ℝ} {U : Box} {D : ℕ → Box}
    (hK : K = lastActiveTheta u) (hu : Contains U u)
    (hd : ∀ n ∈ Finset.Icc 1 K, Contains (D n) (thetaKnot n/u))
    (hs : score M q K U D < SmallShiftInterval.scale^2) :
    ‖realMatrixSymmetricPart (summedCorrectedShiftCore M k u * shiftSignMatrix k)-1‖ < 1 :=
  backendScore_sound intervalBackend hq hk hK hu hd hs

end SmallShiftMatrix

end Nuttall
