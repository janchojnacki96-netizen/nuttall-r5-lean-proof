import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall.LimitTwo

open scoped BigOperators

/-- Apply the moment functional to a coefficient vector after multiplying
by the monomial of degree `t`. -/
def momentPair (h : ℕ → ℝ) (t : ℕ) {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, h (t + j.val) * u j

def appendZero {q : ℕ} (c : Fin q → ℝ) : Fin (q+1) → ℝ :=
  Fin.lastCases 0 c

def shift {q : ℕ} (c : Fin q → ℝ) : Fin (q+1) → ℝ :=
  Fin.cases 0 c

theorem momentPair_appendZero (h : ℕ → ℝ) (t : ℕ) {q : ℕ} (c : Fin q → ℝ) :
    momentPair h t (appendZero c) = momentPair h t c := by
  unfold momentPair appendZero
  rw [Fin.sum_univ_castSucc]
  simp

theorem momentPair_shift (h : ℕ → ℝ) (t : ℕ) {q : ℕ} (c : Fin q → ℝ) :
    momentPair h t (shift c) = momentPair h (t+1) c := by
  unfold momentPair shift
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, mul_zero, zero_add, Fin.val_succ, Fin.cases_succ]
  apply Finset.sum_congr rfl
  intro j _
  rw [show t + (j.val+1) = t+1+j.val by omega]

/-- Difference of the padded first inverse columns in §7. -/
def columnDifference {q : ℕ} (c : Fin q → ℝ) (C : Fin (q+1) → ℝ) :
    Fin (q+1) → ℝ := fun j => C j - appendZero c j

/-- The right side of the Geronimus correction (7.2), in coefficient
form. The scalar is the normalized constant-order moment of the
difference. -/
noncomputable def geronimusCorrection (h : ℕ → ℝ) {q : ℕ}
    (c : Fin q → ℝ) (C : Fin (q+1) → ℝ) : Fin (q+1) → ℝ :=
  let d := columnDifference c C
  fun j => d j / d 0 - (momentPair h 0 d / d 0) * shift c j

private theorem geronimusCorrection_moment (h : ℕ → ℝ) (t : ℕ) {q : ℕ}
    (c : Fin q → ℝ) (C : Fin (q+1) → ℝ) :
    momentPair h t (geronimusCorrection h c C) =
      let d := columnDifference c C
      momentPair h t d / d 0 -
        (momentPair h 0 d / d 0) * momentPair h (t+1) c := by
  unfold geronimusCorrection
  dsimp only
  rw [← momentPair_shift h t c]
  generalize momentPair h 0 (columnDifference c C) = scalar
  simp only [momentPair, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Geronimus construction has constant term one and satisfies
the first `q` unshifted moment equations. The inputs are exactly
the two first-column equations and a nonzero constant difference.
No positivity or asymptotic estimate is asserted. -/
theorem geronimusCorrection_normalized_orthogonal
    (h : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (c : Fin q → ℝ) (C : Fin (q+1) → ℝ)
    (hc : ∀ i < q, momentPair h (i+1) c = if i = 0 then 1 else 0)
    (hC : ∀ i < q+1, momentPair h (i+1) C = if i = 0 then 1 else 0)
    (hd : columnDifference c C 0 ≠ 0) :
    geronimusCorrection h c C 0 = 1 ∧
      ∀ i < q, momentPair h i (geronimusCorrection h c C) = 0 := by
  constructor
  · simp [geronimusCorrection, shift, hd]
  · intro i hi
    rw [geronimusCorrection_moment]
    dsimp only
    by_cases hz : i = 0
    · subst i
      rw [hc 0 hq, ite_eq_left rfl, mul_one, sub_self]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hz)
      have hd' : momentPair h (1+j) (columnDifference c C) = 0 := by
        have hDiff : momentPair h (1+j) (columnDifference c C) =
            momentPair h (j+1) C - momentPair h (j+1) c := by
          rw [Nat.add_comm 1 j, ← momentPair_appendZero h (j+1) c]
          simp [momentPair, columnDifference, mul_sub, Finset.sum_sub_distrib]
        rw [hDiff, hc j (by omega), hC j (by omega), sub_self]
      rw [hd', zero_div, hc (1+j) hi, ite_eq_right (by omega), mul_zero, sub_zero]

private theorem momentPair_head_tail (h : ℕ → ℝ) (t : ℕ) {q : ℕ}
    (u : Fin (q+1) → ℝ) :
    momentPair h t u = h t * u 0 + momentPair h (t+1) (fun j : Fin q => u j.succ) := by
  unfold momentPair
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show t + (j.val+1) = t+1+j.val by omega]

/-- Coefficientwise equality in (7.2), with injectivity of the shifted
Hankel block made explicit. Here `Q` is the normalized vector solving
the unshifted moment equations (the manuscript's border vector). -/
theorem geronimus_identity_of_first_columns
    (h : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (c : Fin q → ℝ) (C Q : Fin (q+1) → ℝ)
    (hc : ∀ i < q, momentPair h (i+1) c = if i = 0 then 1 else 0)
    (hC : ∀ i < q+1, momentPair h (i+1) C = if i = 0 then 1 else 0)
    (hd : columnDifference c C 0 ≠ 0)
    (hQ₀ : Q 0 = 1) (hQ : ∀ i < q, momentPair h i Q = 0)
    (hinj : Function.Injective (fun v : Fin q → ℝ => fun i : Fin q =>
      momentPair h (i.val+1) v)) :
    Q = geronimusCorrection h c C := by
  let v := geronimusCorrection h c C
  have ⟨hv₀,hv⟩ := geronimusCorrection_normalized_orthogonal h hq c C hc hC hd
  have h₀ : Q 0 = v 0 := hQ₀.trans hv₀.symm
  have htail : (fun j : Fin q => Q j.succ) = fun j : Fin q => v j.succ := by
    apply hinj
    funext j
    have H := (hQ j.val j.isLt).trans (hv j.val j.isLt).symm
    change momentPair h j.val Q = momentPair h j.val v at H
    rw [momentPair_head_tail, momentPair_head_tail, h₀] at H
    exact add_left_cancel H
  funext j
  exact Fin.cases h₀ (fun i => congrFun htail i) j

#print axioms geronimusCorrection_normalized_orthogonal
#print axioms geronimus_identity_of_first_columns

end Nuttall.LimitTwo
