import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitIAiryPhysicalTipInverse
import Nuttall.DeficitIAiryLowerReflection
import Nuttall.DeficitIPhysicalTipHRowNorm

namespace Nuttall.DeficitI
open Complex TruncatedDeformation OuterLog Airy Airy.Saddle OuterReflection
open scoped ComplexConjugate Matrix Matrix.Norms.Operator
noncomputable section

private theorem reflected_actualParam_inv_norm
    (P Pi : Mat) (h : Pi*P=1) :
    ‖(d7Reflection false P)⁻¹‖=‖Pi‖ := by
  have hI : (d7Reflection false P)⁻¹=d7Reflection false Pi :=
    Matrix.inv_eq_left_inv (by rw [← d7Reflection_mul,h,d7Reflection_one])
  rw [hI,d7Reflection_norm]

set_option maxHeartbeats 1200000 in
/-- Bound the actual selected and shifted Airy inverse using the
literal factors, valid also as the chart approaches its negative real
axis. No continuity of the chosen sector is required. -/
theorem actual_selected_D7_inverse_norm_of_factors
    {q : ℕ} {a b d ρ : ℝ} {χ : ℝ → ℝ}
    {chart φ : ℂ → ℂ} (lower : Bool) (w : ℂ)
    {r κ T E C₀ CA F₀ Fi₀ N₀ : ℝ} (hr : 0 < r) (hκ : 0 < κ) :
    let wp := if lower then conj w else w
    let z := (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart wp
    let θ := (chart wp).arg
    let s := d7CircleTableSector θ
    let N := actualD7OuterUnit a b d χ (deriv χ) wp
    let F := actualD7HalfWeightUnit d wp
    let f := Complex.exp (weightLog d wp)
    let inside : Bool := @decide
      (physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) wp)
      (Classical.propDecidable _)
    let P := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
    κ*r ≤ ‖z‖ → ‖z‖ ≤ T →
    ‖d7Right z θ‖ ≤ C₀ →
    ‖(physicalAiryMatrix z s)⁻¹‖ ≤ CA →
    ‖(F : Mat)‖ ≤ F₀ → ‖(↑F⁻¹ : Mat)‖ ≤ Fi₀ → ‖(↑N⁻¹ : Mat)‖ ≤ N₀ →
    ‖if inside then d7ExitShear (-d7ExitCoefficient f (φ wp) q) else (1:Mat)‖ ≤ E →
    ‖(if lower then lowerParametrixReflection P w else P w)⁻¹‖ ≤
      E*F₀*C₀*CA*((2*d7B0GrowthConstant κ T)/r^(1/4:ℝ))*Fi₀*N₀ := by
  classical
  intro wp z θ s N F f inside P hzlo hzhi hRight hAiry hF hFi hN hExit
  let U := d7PhysicalParametrix N F s z θ
  let Uinv := (F:Mat)*d7Right z θ*(physicalAiryMatrix z s)⁻¹*d7B0 z θ*(↑F⁻¹:Mat)*(↑N⁻¹:Mat)
  let v := d7ExitCoefficient f (φ wp) q
  let Ei := if inside then d7ExitShear (-v) else (1:Mat)
  let Pi := Ei*Uinv
  have hz : z ≠ 0 := by
    intro H
    have hp := mul_pos hκ hr
    rw [H,norm_zero] at hzlo
    exact hp.not_ge hzlo
  have hUp : U*Uinv=1 ∧ Uinv*U=1 :=
    d7PhysicalParametrix_inverse_pair_tip N F s z θ hz
  have hLocal : Pi*d7ShiftExit inside U v = 1 :=
    (d7ShiftExit_inverse_pair_tip inside U Uinv v hUp).2
  have hP : P wp = d7ShiftExit inside U v := rfl
  have hInv : ‖(if lower then lowerParametrixReflection P w else P w)⁻¹‖ = ‖Pi‖ := by
    cases lower
    · change ‖(P w)⁻¹‖ = ‖Pi‖
      have hP' : P w = d7ShiftExit inside U v := hP
      rw [hP',Matrix.inv_eq_left_inv hLocal]
    · change ‖(lowerParametrixReflection P w)⁻¹‖ = ‖Pi‖
      rw [lowerParametrixReflection]
      have hP' : P (conj w) = d7ShiftExit inside U v := hP
      rw [hP']
      have hParity : d7Reflection false (d7ShiftExit inside U v) =
          (d7ShiftExit inside U v).map conj := by
        simp [d7Reflection,d7ReflectionGauge,d7EntryConj]
      rw [← hParity]
      exact reflected_actualParam_inv_norm _ _ hLocal
  have hB := d7B0_forward_chart_bound z θ r κ T hr hκ hzlo hzhi
  have hEn : ‖Ei‖ ≤ E := hExit
  have hEF := mul_le_mul hEn hF (norm_nonneg _) ((norm_nonneg _).trans hEn)
  have hER := mul_le_mul hEF hRight (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hEn) ((norm_nonneg _).trans hF))
  let L : Mat := Ei*(F:Mat)*d7Right z θ*(physicalAiryMatrix z s)⁻¹
  have hL : ‖L‖ ≤ E*F₀*C₀*CA := by
    have h₁ : ‖Ei*(F:Mat)‖ ≤ ‖Ei‖ * ‖(F:Mat)‖ := Matrix.linfty_opNorm_mul _ _
    have h₂ : ‖Ei*(F:Mat)*d7Right z θ‖ ≤ E*F₀*C₀ :=
      (Matrix.linfty_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans hER)
    exact (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul h₂ hAiry (norm_nonneg _) ((norm_nonneg _).trans h₂))
  have hLB : ‖L*d7B0 z θ‖ ≤ (E*F₀*C₀*CA)*((2*d7B0GrowthConstant κ T)/r^(1/4:ℝ)) :=
    (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul hL hB (norm_nonneg _) ((norm_nonneg _).trans hL))
  have hLBF := (Matrix.linfty_opNorm_mul (L*d7B0 z θ) (↑F⁻¹:Mat)).trans
    (mul_le_mul hLB hFi (norm_nonneg _) ((norm_nonneg _).trans hLB))
  have hLast := (Matrix.linfty_opNorm_mul (L*d7B0 z θ*(↑F⁻¹:Mat)) (↑N⁻¹:Mat)).trans
    (mul_le_mul hLBF hN (norm_nonneg _) ((norm_nonneg _).trans hLBF))
  rw [hInv]
  simpa only [Pi,Uinv,L,mul_assoc] using hLast

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_selected_D7_inverse_norm_of_factors
