import Nuttall.DeficitIAiryPrefactorGrowth
import Nuttall.DeficitIAiryExitShift
import Nuttall.DeficitIOuterPhysicalPrefactor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact sectorwise inverse of the already-defined physical Airy
parametrix. Its singular factor is FORWARD B₀, not B₀⁻¹; the inverse
outer model provides the other quarter-power. -/
namespace Nuttall.DeficitI.Airy.Saddle

open Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Matrix Matrix.Norms.Operator
noncomputable section

theorem d7B0_forward_le_twice_inverse (z : ℂ) (θ : ℝ) :
    ‖d7B0 z θ‖ ≤ 2*‖d7B0Inverse z θ‖ := by
  have hp (α : ℝ) : ‖d7PolarPower ‖z‖ θ α‖ = ‖z‖^α :=
    d7PolarPower_norm ‖z‖ θ α (norm_nonneg _)
  rw [mat2_norm_eq_max_row_sum,d7B0Inverse_norm]
  apply max_le
  · have he :
        ‖d7B0 z θ 0 0‖+‖d7B0 z θ 0 1‖ =
          (‖z‖^(-(1/4:ℝ))+‖z‖^(-(1/4:ℝ)))/Real.sqrt 2 := by
      simp [d7B0,d7Left,Matrix.diagonal_mul,d7Constant,norm_mul,hp,d7Scale_norm]
      <;> ring
    rw [he]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith only [Real.rpow_nonneg (norm_nonneg z) (1/4:ℝ)]
  · have he :
        ‖d7B0 z θ 1 0‖+‖d7B0 z θ 1 1‖ =
          (‖z‖^(1/4:ℝ)+‖z‖^(1/4:ℝ))/Real.sqrt 2 := by
      simp [d7B0,d7Left,Matrix.diagonal_mul,d7Constant,norm_mul,hp,d7Scale_norm]
      <;> ring
    rw [he]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith only [Real.rpow_nonneg (norm_nonneg z) (-(1/4:ℝ))]

/-- The second actual quarter-power, with the forward leading Airy factor. -/
theorem d7B0_forward_chart_bound
    (z : ℂ) (θ r c M : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hl : c*r ≤ ‖z‖) (hu : ‖z‖ ≤ M) :
    ‖d7B0 z θ‖ ≤ (2*d7B0GrowthConstant c M)/r^(1/4:ℝ) := by
  calc
    _ ≤ 2*‖d7B0Inverse z θ‖ := d7B0_forward_le_twice_inverse z θ
    _ ≤ 2*(d7B0GrowthConstant c M/r^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (d7B0Inverse_chart_bound z θ r c M hr hc hl hu) (by norm_num)
    _ = _ := by rw [mul_div_assoc]

/-- The exact inverse in the local physical sector. Neither the inverse
of the Airy matrix nor the inverse of the whole model is a new hypothesis. -/
theorem d7PhysicalParametrix_inverse_pair_tip
    (N F : Matˣ) (s : Sector) (z : ℂ) (θ : ℝ) (hz : z ≠ 0) :
    let P := d7PhysicalParametrix N F s z θ
    let Pi := (F:Mat)*d7Right z θ*(physicalAiryMatrix z s)⁻¹*
      d7B0 z θ*(↑F⁻¹:Mat)*(↑N⁻¹:Mat)
    P*Pi = 1 ∧ Pi*P = 1 := by
  have hd : IsUnit (physicalAiryMatrix z s).det := by
    rw [physicalAiryMatrix_det]
    exact isUnit_one
  let A : Matˣ :=
    ⟨physicalAiryMatrix z s,(physicalAiryMatrix z s)⁻¹,
      Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩
  let U : Matˣ := N*F*(d7B0Unit z θ hz)⁻¹*A*(d7RightUnit z θ)⁻¹*F⁻¹
  have hU : (U:Mat) = d7PhysicalParametrix N F s z θ := rfl
  have hUi : (↑U⁻¹:Mat) = (F:Mat)*d7Right z θ*(physicalAiryMatrix z s)⁻¹*
      d7B0 z θ*(↑F⁻¹:Mat)*(↑N⁻¹:Mat) := by
    change (F:Mat)*(d7Right z θ*((physicalAiryMatrix z s)⁻¹*
      (d7B0 z θ*((↑F⁻¹:Mat)*(↑N⁻¹:Mat))))) = _
    simp only [mul_assoc]
  dsimp only
  rw [← hU,← hUi]
  exact ⟨U.mul_inv,U.inv_mul⟩

/-- The shifted outgoing-ray sector adds exactly the inverse shear
on the left of the inverse. The unshifted region adds the identity. -/
theorem d7ShiftExit_inverse_pair_tip (inside : Bool) (P Pi : Mat) (v : ℂ)
    (h : P*Pi = 1 ∧ Pi*P = 1) :
    let Ei := if inside then d7ExitShear (-v) else 1
    d7ShiftExit inside P v*(Ei*Pi) = 1 ∧ (Ei*Pi)*d7ShiftExit inside P v = 1 := by
  cases inside
  · simpa [d7ShiftExit] using h
  · dsimp [d7ShiftExit]
    obtain ⟨he,hei⟩ := d7ExitShear_inverse v
    constructor
    · calc
        _ = P*((d7ExitShear v*d7ExitShear (-v))*Pi) := by simp only [mul_assoc]
        _ = 1 := by rw [he,one_mul,h.1]
    · calc
        _ = d7ExitShear (-v)*((Pi*P)*d7ExitShear v) := by simp only [mul_assoc]
        _ = 1 := by rw [h.2,one_mul,hei]

end
end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7B0_forward_le_twice_inverse
#print axioms Nuttall.DeficitI.Airy.Saddle.d7B0_forward_chart_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.d7PhysicalParametrix_inverse_pair_tip
#print axioms Nuttall.DeficitI.Airy.Saddle.d7ShiftExit_inverse_pair_tip
