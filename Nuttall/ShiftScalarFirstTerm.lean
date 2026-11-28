import Nuttall.ShiftCorrectionNorm
import Nuttall.ShiftSymmetricParity
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

private noncomputable def firstParityCorrection (M k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  let V := shiftCorrectionMatrix M k 0
  let J := shiftSignMatrix k
  realMatrixSymmetricPart ((V * J + J * V.transpose) * J)

private theorem firstParityCorrection_apply (M k : ℕ) (i j : Fin k) :
    firstParityCorrection M k i j =
      if (Even i.val ↔ Even j.val) then
        shiftCorrectionMatrix M k 0 i j + shiftCorrectionMatrix M k 0 j i else 0 := by
  simp only [firstParityCorrection, realMatrixSymmetricPart, shiftSignMatrix,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul, neg_one_pow_eq_ite]
  by_cases hi : Even i.val <;> by_cases hj : Even j.val <;> simp [hi,hj] <;> ring

private theorem firstParityCorrection_nonneg {M k : ℕ} (hk : k ≤ M+1) (i j : Fin k) :
    0 ≤ firstParityCorrection M k i j := by
  rw [firstParityCorrection_apply]
  split_ifs
  · exact add_nonneg (shiftCorrectionMatrix_entry_nonneg hk zero_le_one i j)
      (shiftCorrectionMatrix_entry_nonneg hk zero_le_one j i)
  · exact le_rfl

private theorem firstParityCorrection_symm (M k : ℕ) (i j : Fin k) :
    firstParityCorrection M k i j = firstParityCorrection M k j i := by
  simp only [firstParityCorrection_apply, iff_comm, add_comm]

private theorem firstParityCorrection_off_le {M k : ℕ} (hk : 2*(k-1) ≤ M)
    (i j : Fin k) (hne : i ≠ j) :
    firstParityCorrection M k i j ≤ Real.exp (-((i.val:ℝ)-j.val)^2/((M:ℝ)+1)) := by
  rw [firstParityCorrection_apply]
  split_ifs
  · rw [shiftCorrectionMatrix_off_diag 0 hne, shiftCorrectionMatrix_off_diag 0 hne.symm]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show shiftTriangular M k i j = 0 by simp [shiftTriangular, not_le_of_gt h], zero_add]
      have h' := shiftTriangular_entry_le_gaussian hk j i
      rwa [show ((j.val:ℝ)-i.val)^2 = ((i.val:ℝ)-j.val)^2 by ring] at h'
    · rw [show shiftTriangular M k j i = 0 by simp [shiftTriangular, not_le_of_gt h], add_zero]
      exact shiftTriangular_entry_le_gaussian hk i j
  · exact Real.exp_nonneg _

private theorem firstParityCorrection_side_sum {M k : ℕ} (hk : 2*(k-1) ≤ M)
    (i : Fin k) (side : Bool) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin k =>
      (if side then j < i else i < j) ∧ j.val%2 = i.val%2), firstParityCorrection M k i j) ≤
      Real.sqrt (Real.pi * ((M:ℝ)+1))/4 := by
  let S := Finset.univ.filter (fun j : Fin k =>
    (if side then j < i else i < j) ∧ j.val%2 = i.val%2)
  let dist (j : Fin k) := if side then i.val-j.val else j.val-i.val
  let f (j : Fin k) := dist j / 2 - 1
  let N := ((M:ℝ)+1)/4
  have hdata (j : Fin k) (hj : j ∈ S) :
      2 ≤ dist j ∧ dist j % 2 = 0 ∧ dist j < k ∧ i ≠ j := by
    obtain ⟨hs, hp⟩ := (Finset.mem_filter.mp hj).2
    have hi := i.isLt
    have hj' := j.isLt
    cases side <;> simp only [dist, Bool.false_eq_true, ite_false, ite_true] at hs ⊢
    · change i.val < j.val at hs
      refine ⟨by omega, by omega, by omega, ?_⟩
      exact ne_of_lt hs
    · change j.val < i.val at hs
      refine ⟨by omega, by omega, by omega, ?_⟩
      exact ne_of_gt hs
  have hinj : Set.InjOn f S := by
    intro j hj l hl h
    obtain ⟨h₁,h₂,_,hne⟩ := hdata j hj
    obtain ⟨h₃,h₄,_,hne'⟩ := hdata l hl
    have hj' := (Finset.mem_filter.mp hj).2.1
    have hl' := (Finset.mem_filter.mp hl).2.1
    change dist j/2-1 = dist l/2-1 at h
    have he : dist j = dist l := by omega
    apply Fin.ext
    cases side <;> simp only [dist, Bool.false_eq_true, ite_false, ite_true] at he hj' hl'
    · change i.val < j.val at hj'
      change i.val < l.val at hl'
      omega
    · change j.val < i.val at hj'
      change l.val < i.val at hl'
      omega
  have hsum : (∑ j ∈ S, firstParityCorrection M k i j) ≤
      ∑ m ∈ Finset.range k, Real.exp (-((m:ℝ)+1)^2/N) := by
    apply Finset.sum_le_sum_of_injOn f hinj
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have hh := (hdata j hj).2.2.1
      exact Finset.mem_range.mpr (by dsimp [f]; omega)
    · intro j hj
      obtain ⟨h₁,h₂,_,hne⟩ := hdata j hj
      have hh : dist j = 2*(f j+1) := by dsimp [f]; omega
      have hh' : (dist j:ℝ) = 2*((f j:ℝ)+1) := by exact_mod_cast hh
      have hsq : ((i.val:ℝ)-j.val)^2 = (dist j:ℝ)^2 := by
        have hside := (Finset.mem_filter.mp hj).2.1
        cases side <;> simp only [dist, Bool.false_eq_true, ite_false, ite_true] at hside ⊢
        · change i.val < j.val at hside
          rw [Nat.cast_sub hside.le]
          ring
        · change j.val < i.val at hside
          rw [Nat.cast_sub hside.le]
      apply (firstParityCorrection_off_le hk i j hne).trans_eq
      rw [hsq, hh']
      congr 1
      dsimp [N]
      field_simp [show (M:ℝ)+1 ≠ 0 by positivity]
      ring
    · intro m _ _
      exact Real.exp_nonneg _
  have hN : 0 < N := by dsimp [N]; positivity
  have hroot : Real.sqrt (Real.pi*N)/2 = Real.sqrt (Real.pi*((M:ℝ)+1))/4 := by
    dsimp [N]
    rw [show Real.pi*(((M:ℝ)+1)/4) = (Real.pi*((M:ℝ)+1))/4 by ring,
      Real.sqrt_div (by positivity : 0 ≤ Real.pi*((M:ℝ)+1)),
      show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  exact hsum.trans ((sum_shift_gaussian_le k hN).trans_eq hroot)

private theorem firstParityCorrection_rowsum {M k : ℕ} (hk : 2*(k-1) ≤ M) (i : Fin k) :
    (∑ j : Fin k, firstParityCorrection M k i j) ≤ 1+Real.sqrt (Real.pi*((M:ℝ)+1))/2 := by
  let L := Finset.univ.filter (fun j : Fin k => j < i ∧ j.val%2 = i.val%2)
  let U := Finset.univ.filter (fun j : Fin k => i < j ∧ j.val%2 = i.val%2)
  have hl : (∑ j ∈ L, firstParityCorrection M k i j) ≤ Real.sqrt (Real.pi*((M:ℝ)+1))/4 :=
    firstParityCorrection_side_sum hk i true
  have hu : (∑ j ∈ U, firstParityCorrection M k i j) ≤ Real.sqrt (Real.pi*((M:ℝ)+1))/4 :=
    firstParityCorrection_side_sum hk i false
  have hdiag : firstParityCorrection M k i i = 1 := by
    rw [firstParityCorrection_apply, ite_eq_left (Iff.rfl),
      shiftCorrectionMatrix_diag (by omega)]
    norm_num
  have hsplit : (∑ j : Fin k, firstParityCorrection M k i j) =
      (∑ j ∈ L, firstParityCorrection M k i j) +
        (∑ j ∈ U, firstParityCorrection M k i j) + 1 := by
    rw [show (1:ℝ) = ∑ j : Fin k, (if j=i then firstParityCorrection M k i j else 0) by
      simp [hdiag]]
    simp only [L,U,Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with h | rfl | h
    · by_cases hp : j.val%2 = i.val%2
      · simp [h,h.ne,hp,not_lt_of_ge h.le]
      · have hz : firstParityCorrection M k i j = 0 := by
          rw [firstParityCorrection_apply, ite_eq_right (by
            simp only [Nat.even_iff]
            omega)]
        simp [h,h.ne,hp,not_lt_of_ge h.le,hz]
    · simp
    · by_cases hp : j.val%2 = i.val%2
      · simp [h,h.ne',hp,not_lt_of_ge h.le]
      · have hz : firstParityCorrection M k i j = 0 := by
          rw [firstParityCorrection_apply, ite_eq_right (by
            simp only [Nat.even_iff]
            omega)]
        simp [h,h.ne',hp,not_lt_of_ge h.le,hz]
  rw [hsplit]
  linarith only [hl,hu]

theorem norm_firstParityCorrection_le {M k : ℕ} (hk : 2*(k-1) ≤ M) :
    ‖firstParityCorrection M k‖ ≤ 1+Real.sqrt (Real.pi*((M:ℝ)+1))/2 := by
  apply norm_matrix_le_of_row_col_sum _ (firstParityCorrection_nonneg (by omega)) (by positivity)
    (firstParityCorrection_rowsum hk)
  intro j
  simpa only [firstParityCorrection_symm M k] using firstParityCorrection_rowsum hk j

/-- The sharp first-term estimate on the symmetric signed matrix. -/
theorem norm_firstScalarSigned_term_le {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {r u b : ℝ} (hr : 0 < r) (hrM : r ≤ (M:ℝ)+1) (hu : 0 ≤ u) (hub : u ≤ b) :
    let J := shiftSignMatrix k
    let V := shiftCorrectionMatrix M k 0
    ‖realMatrixSymmetricPart ((J-(u/((M:ℝ)+1)) • (V*J+J*V.transpose))*J)-1‖ ≤
      b*(1/r+Real.sqrt (Real.pi/r)/2) := by
  let J := shiftSignMatrix k
  let V := shiftCorrectionMatrix M k 0
  let N := (M:ℝ)+1
  let q := u/N
  let A := (V*J+J*V.transpose)*J
  have hJJ : J*J = 1 := by
    change Matrix.diagonal (fun i : Fin k => (-1:ℝ)^i.val) *
      Matrix.diagonal (fun i : Fin k => (-1:ℝ)^i.val) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← mul_pow]
    norm_num
  have hdiff : realMatrixSymmetricPart ((J-q • (V*J+J*V.transpose))*J)-1 =
      -(q • firstParityCorrection M k) := by
    rw [sub_mul, Matrix.smul_mul, hJJ]
    change realMatrixSymmetricPart (1-q • A)-1 = -(q • realMatrixSymmetricPart A)
    ext i j
    simp only [realMatrixSymmetricPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.transpose_apply, Matrix.neg_apply, smul_eq_mul]
    rw [show (1 : Matrix (Fin k) (Fin k) ℝ) j i = (1 : Matrix (Fin k) (Fin k) ℝ) i j by
      simp [Matrix.one_apply, eq_comm]]
    ring
  have hN : 0 < N := hr.trans_le hrM
  have hb : 0 ≤ b := hu.trans hub
  have hq : 0 ≤ q := div_nonneg hu hN.le
  have hident (x : ℝ) (hx : 0 < x) :
      (1+Real.sqrt (Real.pi*x)/2)/x = 1/x+Real.sqrt (Real.pi/x)/2 := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.2 hx).ne', hx.ne']
    nlinarith only [Real.sq_sqrt hx.le, mul_nonneg Real.pi_pos.le hx.le,
      congrArg (fun y : ℝ => Real.sqrt Real.pi*y) (Real.sq_sqrt hx.le)]
  have hsmall : 1/N+Real.sqrt (Real.pi/N)/2 ≤ 1/r+Real.sqrt (Real.pi/r)/2 := by
    have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hr hrM)
    exact add_le_add (one_div_le_one_div_of_le hr hrM)
      (div_le_div_of_nonneg_right h (by norm_num))
  change ‖realMatrixSymmetricPart ((J-q • (V*J+J*V.transpose))*J)-1‖ ≤ _
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hq]
  calc
    _ ≤ q*(1+Real.sqrt (Real.pi*N)/2) :=
      mul_le_mul_of_nonneg_left (norm_firstParityCorrection_le hk) hq
    _ = u*(1/N+Real.sqrt (Real.pi/N)/2) := by
      rw [show q*(1+Real.sqrt (Real.pi*N)/2) = u*((1+Real.sqrt (Real.pi*N)/2)/N) by
        dsimp [q]
        ring, hident N hN]
    _ ≤ _ := mul_le_mul hub hsmall (by positivity) hb

theorem norm_firstScalarCorrected_term_le {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {r u b : ℝ} (hr : 0 < r) (hrM : r ≤ (M:ℝ)+1) (hu : 0 ≤ u) (hub : u ≤ b) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u 0 * shiftSignMatrix k)-1‖ ≤
      b*(1/r+Real.sqrt (Real.pi/r)/2) := by
  unfold correctedShiftCore
  rw [shiftCore_zero M k (by omega)]
  exact norm_firstScalarSigned_term_le hk hr hrM hu hub

#print axioms norm_firstParityCorrection_le
#print axioms norm_firstScalarSigned_term_le
#print axioms norm_firstScalarCorrected_term_le

end Nuttall
