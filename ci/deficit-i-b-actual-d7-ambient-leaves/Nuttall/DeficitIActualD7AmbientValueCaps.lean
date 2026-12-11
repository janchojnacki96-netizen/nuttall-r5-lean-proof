import Nuttall.DeficitIAiryActualCircleValueFields
import Nuttall.DeficitIPhysicalTipHBoundedFactors

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation CurvedRoot CurvedQuarterRoot OuterModel
open OuterLog SzegoRegularizedTrace SzegoInfinity SzegoLocalTubeBound SzegoPhysicalTube
open PhysicalCutClearance OuterPhysicalPrefactor Airy Airy.Saddle
open scoped Matrix Matrix.Norms.Operator
noncomputable section

/-- The actual value-side outer unit is controlled throughout the
tube away from either tip, not just exactly on the reference circle.
No continuity across the original cut is used. -/
theorem actual_D7_value_caps_off_cut_in_tube
    {a b Xr L δ Kmax d ρ M r T : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hL : 0 ≤ L) (hr : 0 < r) (hT : 0 < T)
    (hw : w ∈ physicalCutTube (curvedCut b χ) (M*ρ)) (hoff : w ∉ curvedCut b χ)
    (hA : r ≤ ‖w-cartPoint a b‖) (hB : r ≤ ‖w-cartPoint a (-b)‖)
    (hA' : ‖w-cartPoint a b‖ ≤ T) (hB' : ‖w-cartPoint a (-b)‖ ≤ T) :
    let N := actualD7OuterUnit a b d χ (deriv χ) w
    let F := actualD7HalfWeightUnit d w
    let G := physicalSzegoValueCap δ Kmax
    let cap := 2*Real.exp (szegoInfinityExponentCap G L)*
      Real.exp (physicalSzegoExponentCap δ Kmax L)*quarterLensBound 1 T r
    ‖(↑N⁻¹ : Mat)‖ ≤ cap ∧
    ‖(F : Mat)‖ ≤ Real.exp (G/2) ∧ ‖(↑F⁻¹ : Mat)‖ ≤ Real.exp (G/2) := by
  intro N F G cap
  obtain ⟨hI,hIi⟩ := szegoInfinity_norm_and_inv_norm_le_of_local_data HS
  obtain ⟨hD,hDi⟩ := szegoFunction_norm_and_inv_norm_le_in_tube HT HS hL hw hoff
  obtain ⟨hγ,hγi⟩ := curvedGamma_and_inv_le_of_tip_distances (by norm_num : (0:ℝ)<1)
    hT hr (by simpa only [one_mul] using hA) (by simpa only [one_mul] using hB) hA' hB'
  have hnorm := outerModel_norms_le hI hIi hD hDi hγ hγi
  have hG : ‖weightLog d w‖ ≤ G := HS.value_bound w hw
  have hF : ‖(physicalTipHalfWeightUnit d w : Mat)‖ ≤ Real.exp (G/2) ∧
      ‖(↑(physicalTipHalfWeightUnit d w)⁻¹ : Mat)‖ ≤ Real.exp (G/2) :=
    physicalTipHalfWeight_both_norm_le hG
  have hId : actualD7HalfWeightUnit d w = physicalTipHalfWeightUnit d w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨hnorm.2,by simpa only [F,hId] using hF⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_D7_value_caps_off_cut_in_tube
