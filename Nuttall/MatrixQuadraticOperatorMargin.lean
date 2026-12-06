import Nuttall.MatrixQuadraticMargin
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Nuttall

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

theorem abs_quadratic_le_l2_opNorm_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (x : ι → ℝ) : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖*(x ⬝ᵥ x) := by
  let v := (EuclideanSpace.equiv ι ℝ).symm x
  let w := (EuclideanSpace.equiv ι ℝ).symm (E *ᵥ x)
  have hw : ‖w‖ ≤ ‖E‖*‖v‖ := by
    simpa [w, v] using Matrix.l2_opNorm_mulVec E v
  have hxw : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖v‖*‖w‖ := by
    have h := abs_real_inner_le_norm v w
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v, w, dotProduct_comm] using h
  have hxx : x ⬝ᵥ x = ‖v‖^2 := by
    have h := real_inner_self_eq_norm_sq v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v] using h
  calc
    _ ≤ ‖v‖*(‖E‖*‖v‖) := hxw.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    _ = _ := by rw [hxx]; ring

/-- The gap against a perturbation measured in Euclidean operator norm
does not lose a factor depending on matrix dimension. -/
theorem det_pos_of_quadratic_l2_opNorm_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A E : Matrix ι ι ℝ) {μ : ℝ}
    (hA : ∀ x : ι → ℝ, μ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hμ : ‖E‖ < μ) : 0 < (A+E).det := by
  apply det_pos_of_quadratic_margin
  intro x hx
  rw [Matrix.add_mulVec, dotProduct_add]
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have hxp : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne hxx (Ne.symm (fun h => hx (dotProduct_self_eq_zero.mp h)))
  have hgap := mul_pos (sub_pos.mpr hμ) hxp
  have hE := (abs_le.mp (abs_quadratic_le_l2_opNorm_mul_self E x)).1
  linarith only [hgap, hA x, hE]

#print axioms det_pos_of_quadratic_l2_opNorm_margin

end Nuttall
