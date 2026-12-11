import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-! The one-row matrix norm is exactly the sum of its entries' norms.
This is the compatible operator norm for multiplying by the actual
right inverse, with no transpose or change of project convention. -/
namespace Nuttall.DeficitI

open scoped Matrix Matrix.Norms.Operator
noncomputable section

theorem physicalTip_row_mul_norm_le
    (S : Fin 2 → ℂ) (Pi : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul S Pi)‖ ≤
      (‖S 0‖+‖S 1‖)*‖Pi‖ := by
  have hrow : ‖Matrix.replicateRow (Fin 1) S‖ = ∑ j, ‖S j‖ :=
    Matrix.linfty_opNorm_replicateRow (ι := Fin 1) S
  have hsum : (∑ j : Fin 2, ‖S j‖) = ‖S 0‖+‖S 1‖ := Fin.sum_univ_two _
  rw [Matrix.replicateRow_vecMul]
  calc
    _ ≤ ‖Matrix.replicateRow (Fin 1) S‖*‖Pi‖ := Matrix.linfty_opNorm_mul _ _
    _ = _ := congrArg (fun t : ℝ => t*‖Pi‖) (hrow.trans hsum)

/-- Use the exact actual inverse order E⁻¹ F T Airy⁻¹ B₀ F⁻¹ N⁻¹,
grouping the bounded left and middle factors, never commuting them.
This supplies the norm premise of the small endpoint closing arc. -/
theorem physicalTip_row_right_quarter_product
    (S : Fin 2 → ℂ) {L Q₁ M Q₂ : Matrix (Fin 2) (Fin 2) ℂ}
    {W A B C₁ C₂ : ℝ}
    (hS : ‖S 0‖+‖S 1‖ ≤ W) (hL : ‖L‖ ≤ C₁) (hM : ‖M‖ ≤ C₂)
    (hQ₁ : ‖Q₁‖ ≤ A) (hQ₂ : ‖Q₂‖ ≤ B) :
    ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul S (L*Q₁*M*Q₂))‖ ≤
      (W*C₁*C₂)*A*B := by
  have hW : 0 ≤ W := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hS
  have hc₁ : 0 ≤ C₁ := (norm_nonneg _).trans hL
  have hA : 0 ≤ A := (norm_nonneg _).trans hQ₁
  have hc₂ : 0 ≤ C₂ := (norm_nonneg _).trans hM
  have hLQ : ‖L*Q₁‖ ≤ C₁*A :=
    (Matrix.linfty_opNorm_mul L Q₁).trans (mul_le_mul hL hQ₁ (norm_nonneg _) hc₁)
  have hLQM : ‖L*Q₁*M‖ ≤ C₁*A*C₂ :=
    (Matrix.linfty_opNorm_mul (L*Q₁) M).trans
      (mul_le_mul hLQ hM (norm_nonneg _) (mul_nonneg hc₁ hA))
  have hPi : ‖L*Q₁*M*Q₂‖ ≤ C₁*A*C₂*B :=
    (Matrix.linfty_opNorm_mul (L*Q₁*M) Q₂).trans
      (mul_le_mul hLQM hQ₂ (norm_nonneg _) (mul_nonneg (mul_nonneg hc₁ hA) hc₂))
  exact ((physicalTip_row_mul_norm_le S (L*Q₁*M*Q₂)).trans
    (mul_le_mul hS hPi (norm_nonneg _) hW)).trans_eq (by ring)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTip_row_mul_norm_le
#print axioms Nuttall.DeficitI.physicalTip_row_right_quarter_product
