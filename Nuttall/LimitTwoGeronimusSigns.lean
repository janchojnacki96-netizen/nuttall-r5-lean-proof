import Nuttall.LimitTwoGeronimusMatrix
import Mathlib.Tactic.Linarith

namespace Nuttall.LimitTwo

/-- The noncancellation step in (7.3). When the two first-column
constant coefficients have opposite signs, the absolute value of
their difference is the sum of their absolute values. -/
theorem abs_columnDifference_zero_of_opposite_signs {q : ℕ} (hq : 0 < q)
    (c : Fin q → ℝ) (C : Fin (q+1) → ℝ)
    (h : C 0 * c ⟨0,hq⟩ < 0) :
    |columnDifference c C 0| = |C 0| + |c ⟨0,hq⟩| ∧ columnDifference c C 0 ≠ 0 := by
  have E : columnDifference c C 0 = C 0 - c ⟨0,hq⟩ := by
    change C 0 - Fin.lastCases 0 c 0 = _
    have hz : (0 : Fin (q+1)) = (⟨0,hq⟩ : Fin q).castSucc := by
      apply Fin.ext
      rfl
    rw [show Fin.lastCases 0 c (0 : Fin (q+1)) = c ⟨0,hq⟩ by rw [hz, Fin.lastCases_castSucc]]
  rw [E]
  rcases mul_neg_iff.mp h with ⟨hC,hc⟩ | ⟨hC,hc⟩
  · have H : 0 < C 0 - c ⟨0,hq⟩ := by linarith
    rw [abs_of_pos H, abs_of_pos hC, abs_of_neg hc]
    exact ⟨sub_eq_add_neg .., H.ne'⟩
  · have H : C 0 - c ⟨0,hq⟩ < 0 := by linarith
    rw [abs_of_neg H, abs_of_neg hC, abs_of_pos hc]
    exact ⟨by ring, H.ne⟩

#print axioms abs_columnDifference_zero_of_opposite_signs

open scoped Matrix BigOperators

/-- The constant coefficient of a first inverse column is the
principal cofactor divided by the determinant. This is the unsigned
matrix identity underlying the expression for `b_q` in (7.3). -/
theorem firstInverseColumn_zero_eq_principal_cofactor (h : ℕ → ℝ) (q : ℕ)
    (hnz : (shiftedMomentMatrix h (q+1)).det ≠ 0) :
    firstInverseColumn h (q+1) 0 =
      ((shiftedMomentMatrix h (q+1)).submatrix Fin.succ Fin.succ).det /
        (shiftedMomentMatrix h (q+1)).det := by
  let A := shiftedMomentMatrix h (q+1)
  let e (i : Fin (q+1)) : ℝ := if i.val = 0 then 1 else 0
  have H := Matrix.det_smul_inv_mulVec_eq_cramer A e (isUnit_iff_ne_zero.mpr hnz)
  have E := congrFun H 0
  change A.det * firstInverseColumn h (q+1) 0 = Matrix.cramer A e 0 at E
  rw [Matrix.cramer_apply] at E
  let A' := A.updateCol 0 e
  have sub : A'.submatrix Fin.succ Fin.succ = A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [A', Matrix.submatrix_apply, Matrix.updateCol_apply, Fin.succ_ne_zero]
  have D : A'.det = (A.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [A', Matrix.updateCol_self]
    have hcol (i : Fin q) : A' i.succ 0 = 0 := by
      simp [A', Matrix.updateCol_apply, e]
    change (-1 : ℝ)^((0 : Fin (q+1)).val) * A' 0 0 *
        (A'.submatrix (0 : Fin (q+1)).succAbove Fin.succ).det +
      (∑ i : Fin q, (-1 : ℝ)^i.succ.val * A' i.succ 0 *
        (A'.submatrix i.succ.succAbove Fin.succ).det) = _
    simp only [hcol, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_mul, Fin.succAbove_zero, sub]
    simp [A', Matrix.updateCol_apply, e]
  change A.det * firstInverseColumn h (q+1) 0 = A'.det at E
  rw [D, mul_comm] at E
  exact (eq_div_iff hnz).mpr E

#print axioms firstInverseColumn_zero_eq_principal_cofactor


end Nuttall.LimitTwo
