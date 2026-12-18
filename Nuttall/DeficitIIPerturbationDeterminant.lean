import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace Nuttall.DeficitII

open scoped BigOperators

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

section PrincipalMinors

variable {R : Type*} [CommRing R]

/-- Principal minor indexed by a finite subset. -/
def principalMinor
    (M : Matrix n n R) (s : Finset n) : R :=
  (M.submatrix
    (Subtype.val : s → n)
    (Subtype.val : s → n)).det

/-- The empty principal minor is equal to one. -/
theorem principalMinor_empty
    (M : Matrix n n R) :
    principalMinor M ∅ = 1 := by
  unfold principalMinor
  apply Matrix.det_eq_one_of_card_eq_zero
  simp

set_option backward.isDefEq.respectTransparency.types false in
/-- Exact expansion over every principal minor,
including the empty minor. -/
theorem det_one_add_eq_sum_principalMinors
    (M : Matrix n n R) :
    (1 + M).det =
      ∑ s : Finset n, principalMinor M s := by
  let D := Matrix.detRowAlternating (n := n) (R := R)
  calc
    (1 + M).det =
        D ((fun i => M i) +
          (fun i => (1 : Matrix n n R) i)) := by
      change (1 + M).det = (M + 1).det
      rw [add_comm]
    _ = ∑ s : Finset n,
        D (s.piecewise
          (fun i => M i)
          (fun i => (1 : Matrix n n R) i)) :=
      D.map_add_univ _ _
    _ = ∑ s : Finset n, principalMinor M s := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      change
        (Matrix.of
          (s.piecewise M.row
            (1 : Matrix n n R).row)).det =
        (M.submatrix
          (Subtype.val : s → n)
          (Subtype.val : s → n)).det
      exact Matrix.det_piecewise_one_eq_submatrix_det M s

end PrincipalMinors

section Perturbation

variable {K : Type*} [Field K]

/-- Exact determinant ratio with a nonsingular denominator. -/
theorem det_add_div_det
    (A E : Matrix n n K)
    (hA : A.det ≠ 0) :
    (A + E).det / A.det =
      (1 + A⁻¹ * E).det := by
  have hunit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr hA
  have hfactor :
      A * (1 + A⁻¹ * E) = A + E := by
    rw [mul_add, mul_one,
      Matrix.mul_nonsing_inv_cancel_left A E hunit]
  apply (div_eq_iff hA).mpr
  rw [← hfactor, Matrix.det_mul, mul_comm A.det]

/-- Full finite principal-minor expansion of the
perturbation determinant ratio. -/
theorem det_add_div_det_eq_sum_principalMinors
    (A E : Matrix n n K)
    (hA : A.det ≠ 0) :
    (A + E).det / A.det =
      ∑ s : Finset n,
        principalMinor (A⁻¹ * E) s := by
  rw [det_add_div_det A E hA,
    det_one_add_eq_sum_principalMinors]

end Perturbation

end

end Nuttall.DeficitII
