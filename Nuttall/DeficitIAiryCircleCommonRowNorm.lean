import Nuttall.DeficitIAiryCircleCommonRowOrientation
import Mathlib.Analysis.Matrix.Normed

/-! Quantitative norm transfer for the two ordinary H circle
banks. A bound on the actual common S is the only row-dependent
input. This transfer uses the actual inverse orientation; a
forward jump bound alone is not substituted for it. -/
namespace Nuttall.DeficitI

open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle Nuttall.DeficitI.JumpAlgebra
open scoped Matrix.Norms.Operator BigOperators Matrix

noncomputable section

set_option autoImplicit false

private theorem d7_row_sum_norm_mul_le (y : Row2) (A : Mat) :
    (∑ j, ‖(y ᵥ* A) j‖) ≤ (∑ j, ‖y j‖)*‖A‖ := by
  have hEq : Matrix.replicateRow (Fin 1) (y ᵥ* A)=Matrix.replicateRow (Fin 1) y*A := by
    ext i j
    rfl
  calc
    (∑ j, ‖(y ᵥ* A) j‖) = ‖Matrix.replicateRow (Fin 1) (y ᵥ* A)‖ :=
      (Matrix.linfty_opNorm_replicateRow (y ᵥ* A)).symm
    _ ≤ ‖Matrix.replicateRow (Fin 1) y‖*‖A‖ := by
      rw [hEq]
      exact Matrix.linfty_opNorm_mul _ _
    _ = (∑ j, ‖y j‖)*‖A‖ :=
      congrArg (fun x : ℝ => x*‖A‖)
        (Matrix.linfty_opNorm_replicateRow y : ‖Matrix.replicateRow (Fin 1) y‖=(∑ j, ‖y j‖))

/-- The two ordinary side values of the *same* physical row are
bounded by its S amplitude, in the same row `ℓ¹` norm as the
induced matrix norm. No continuity or finiteness of its source
row is obtained from the smallness of the jump. -/
theorem d7Circle_common_row_sum_norm_bounds
    {q ρ κ ε c K W M : ℝ}
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M)
    (lower : Bool) (y : Row2) :
    let P : Mat := if lower then T.Pl else d7CircleUpper T
    let N : Matˣ := if lower then T.Nl else T.Nu
    let Yin : Row2 := y ᵥ* P⁻¹
    let Yout : Row2 := y ᵥ* (↑N⁻¹ : Mat)
    let R := K/ρ^(1/4:ℝ)
    (∑ j, ‖Yout j‖) ≤ (∑ j, ‖y j‖)*R ∧
      (∑ j, ‖Yin j‖) ≤ 2*((∑ j, ‖y j‖)*R) := by
  intro P N Yin Yout R
  have hN : ‖(↑N⁻¹ : Mat)‖≤R := by
    cases lower
    · exact T.hNui
    · have hUnit : T.Nl=d7ReflectionUnit false T.Nu := by
        apply Units.ext
        simpa only [d7ReflectionUnit_val] using T.hNl
      change ‖(↑T.Nl⁻¹ : Mat)‖≤R
      rw [hUnit,d7ReflectionUnit_inv,d7Reflection_norm]
      exact T.hNui
  have hy : 0≤∑ j, ‖y j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hout : (∑ j, ‖Yout j‖) ≤ (∑ j, ‖y j‖)*R :=
    (d7_row_sum_norm_mul_le y (↑N⁻¹ : Mat)).trans (mul_le_mul_of_nonneg_left hN hy)
  let J := d7CircleJump T lower true
  have hJm : ‖J-1‖≤1 := (d7_circle_jump_bound T B lower true).trans (by linarith only [B.hhalf])
  have hJ : ‖J‖≤2 := by
    calc
      ‖J‖ = ‖J-1+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖J-1‖+‖(1:Mat)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith only [hJm]
  have hin : Yin=Yout ᵥ* J := (d7CircleJump_common_row_orientations T B lower y).2
  refine ⟨hout,?_⟩
  rw [hin]
  calc
    (∑ j, ‖(Yout ᵥ* J) j‖) ≤ (∑ j, ‖Yout j‖)*‖J‖ := d7_row_sum_norm_mul_le Yout J
    _ ≤ (∑ j, ‖Yout j‖)*2 :=
      mul_le_mul_of_nonneg_left hJ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ 2*((∑ j, ‖y j‖)*R) := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_right hout (by norm_num)

end

#print axioms Nuttall.DeficitI.d7Circle_common_row_sum_norm_bounds

end Nuttall.DeficitI
