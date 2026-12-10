import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI

open scoped Matrix Matrix.Norms.Operator

noncomputable section

abbrev D8Row := EuclideanSpace ℂ (Fin 2)

abbrev D8JumpMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Physical right multiplication of a row,
retaining the Euclidean Hilbert-space norm. -/
def d8RowMul
    (h : D8Row) (Δ : D8JumpMatrix) : D8Row :=
  WithLp.toLp 2 (WithLp.ofLp h ᵥ* Δ)

@[simp]
theorem d8RowMul_apply
    (h : D8Row) (Δ : D8JumpMatrix)
    (j : Fin 2) :
    d8RowMul h Δ j =
      ∑ i : Fin 2, h i * Δ i j :=
  rfl

/-- Euclidean norm is bounded by the sum
of the two component norms. -/
theorem d8_row_norm_le_sum
    (h : D8Row) :
    ‖h‖ ≤ ∑ i : Fin 2, ‖h i‖ := by

  apply (sq_le_sq₀
    (norm_nonneg h) (by positivity)).mp

  simp only [
    EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]

  nlinarith [
    mul_nonneg
      (norm_nonneg (h 0))
      (norm_nonneg (h 1))]

/-- Sharp comparison in dimension two. -/
theorem d8_row_sum_le_sqrt_two_norm
    (h : D8Row) :
    (∑ i : Fin 2, ‖h i‖) ≤
      Real.sqrt 2 * ‖h‖ := by

  apply (sq_le_sq₀
    (by positivity) (by positivity)).mp

  rw [mul_pow,
    Real.sq_sqrt
      (by norm_num : (0 : ℝ) ≤ 2)]

  simp only [
    EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]

  nlinarith [
    sq_nonneg (‖h 0‖ - ‖h 1‖)]

/-- Use a genuine 1×2 matrix to reuse the
existing row-sum operator norm inequality. -/
private theorem d8_row_sum_mul_le
    (v : Fin 2 → ℂ) (Δ : D8JumpMatrix) :

    (∑ j : Fin 2, ‖(v ᵥ* Δ) j‖) ≤
      (∑ i : Fin 2, ‖v i‖) * ‖Δ‖ := by

  have hR :
      Matrix.replicateRow (Fin 1) v * Δ =
        Matrix.replicateRow (Fin 1)
          (v ᵥ* Δ) := by

    apply Matrix.ext
    intro i j

    simp only [
      Matrix.mul_apply,
      Matrix.replicateRow_apply,
      Matrix.vecMul_apply_eq_sum]

  have H :=
    Matrix.linfty_opNorm_mul
      (Matrix.replicateRow (Fin 1) v) Δ

  have hh (w : Fin 2 → ℂ) : ‖Matrix.replicateRow (Fin 1) w‖ = ∑ i, ‖w i‖ := by
    rw [Matrix.linfty_opNorm_def]
    simp [Matrix.replicateRow_apply, NNReal.coe_sum]
  rw [hR, hh, hh] at H
  exact H

/-- Main D7 → D8 norm adapter.

The row norm is Euclidean.
The matrix norm is the maximum absolute
row sum, exactly as in D7. -/
theorem d8_row_mul_norm_le
    (h : D8Row) (Δ : D8JumpMatrix) :

    ‖d8RowMul h Δ‖ ≤
      Real.sqrt 2 * ‖h‖ * ‖Δ‖ := by

  calc
    _ ≤ ∑ j : Fin 2, ‖d8RowMul h Δ j‖ :=
      d8_row_norm_le_sum (d8RowMul h Δ)

    _ ≤ (∑ i : Fin 2, ‖h i‖) * ‖Δ‖ :=
      d8_row_sum_mul_le (WithLp.ofLp h) Δ

    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (d8_row_sum_le_sqrt_two_norm h)
        (norm_nonneg Δ)

/-- Interface for the pointwise density bound
required by cauchyTrace_eq_zero_of_smallNorm. -/
theorem d8_row_mul_norm_le_of_bound
    (h : D8Row) (Δ : D8JumpMatrix)
    (δ : ℝ)
    (hΔ : ‖Δ‖ ≤ δ) :

    ‖d8RowMul h Δ‖ ≤
      (Real.sqrt 2 * δ) * ‖h‖ := by

  calc
    _ ≤ (Real.sqrt 2 * ‖h‖) * ‖Δ‖ :=
      d8_row_mul_norm_le h Δ

    _ ≤ (Real.sqrt 2 * ‖h‖) * δ :=
      mul_le_mul_of_nonneg_left
        hΔ (by positivity)

    _ = _ := by ring

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_row_norm_le_sum
#print axioms Nuttall.DeficitI.d8_row_sum_le_sqrt_two_norm
#print axioms Nuttall.DeficitI.d8_row_mul_norm_le
#print axioms Nuttall.DeficitI.d8_row_mul_norm_le_of_bound

