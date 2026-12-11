import Nuttall.DeficitICauchyActualContinuationOffAuxK
import Nuttall.DeficitICauchyActualJoinedBankOffsetFromK
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot
open LensEndpointAngles LensPhysicalOrientation LensActualEndpointSupport LensHorizontalOverlap
open LensCommonCollar LensGlobalBlend
noncomputable section

/-- The exact clipped native opened bank (frame collars AND seven
continuation parents) avoids auxiliary K. There is no premise of
lip disjointness. The two slit receipts are supplied by the checked
same-chart full-slit C theorem; the middle offsets are physical. -/
theorem d8_actual_complete_stopped_bank_disjoint_K
    (E : Bool→CauchyLensEndpointAssemblyData)
    (right : Bool) (M : D8StoppedLipParent→CauchyAnalyticSource) (Lip : Set ℂ)
    {ZL ZU : ℂ→ℂ} {ρ c₁ C₁ stopL stopU S b : ℝ}
    {gL c gU χ : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (hLabel : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hG : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hLip : Lip=((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
      ⋃ j, (M j).closedSource))
    (hZL : (E false).chart.Z=ZL) (hZU : (E true).chart.Z=ZU)
    (hStopL : ((E false).collar (endpointLensUpper false right)).stop=C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true right)).stop=C₁*ρ)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hEndL : 2*(C₁*ρ)≤stopL) (hEndU : 2*(C₁*ρ)≤stopU)
    (hRoomL : stopL≤S) (hRoomU : stopU≤S)
    (hSlitL : ∀ l∈closedBall (0:ℂ) S, l∈Complex.slitPlane → ZL l∉curvedCut b χ)
    (hSlitU : ∀ l∈closedBall (0:ℂ) S, l∈Complex.slitPlane → ZU l∉curvedCut b χ)
    (hGL : ∀ y∈Icc lL rL, gL y≠χ y)
    (hGC : ∀ y∈Icc rL u₀, c y≠χ y)
    (hGU : ∀ y∈Icc u₀ u₁, gU y≠χ y) :
    Disjoint Lip (curvedCut b χ) := by
  let jL := endpointLensUpper false right
  let jU := endpointLensUpper true right
  let sL := ((E false).collar jL).start
  let sU := ((E true).collar jU).start
  have hStartL : sL≤C₁*ρ := by
    have H := ((E false).collar jL).regular.ordered
    rwa [hStopL] at H
  have hStartU : sU≤C₁*ρ := by
    have H := ((E true).collar jU).regular.ordered
    rwa [hStopU] at H
  have hdL := d8_actual_radial_support_disjoint_K_of_full_slit ZL jL hρ hc hC hSmall
    ((E false).collar jL).start_pos hStartL hEndL hRoomL hSlitL
  have hdU := d8_actual_radial_support_disjoint_K_of_full_slit ZU jU hρ hc hC hSmall
    ((E true).collar jU).start_pos hStartU hEndU hRoomU hSlitU
  have hEquiv := hLabel.physical_lip_union_eq_model_middle hG E hZL hZU hStopL hStopU
  rw [hLip,hEquiv]
  apply Set.disjoint_left.mpr
  rintro z ((hz|hz)|hz) hk
  · exact Set.disjoint_left.mp hdL hz hk
  · exact Set.disjoint_left.mp hdU hz hk
  · obtain ⟨y,hy,rfl⟩ := hz
    let G := d8LipMiddleAbscissa rL u₀ gL c gU
    have hI : G y=χ y := by
      have H := hk.2
      simpa [G,graphPoint,Complex.mul_re,Complex.mul_im] using H
    by_cases hY : y≤rL
    · have hy' : y∈Icc lL rL := ⟨hy.1,hY⟩
      have hEq : G y=gL y := hG.restrictions.1 hy'
      exact hGL y hy' (hEq.symm.trans hI)
    · by_cases hZ : u₀≤y
      · have hy' : y∈Icc u₀ u₁ := ⟨hZ,hy.2⟩
        have hEq : G y=gU y := hG.restrictions.2.2 hy'
        exact hGU y hy' (hEq.symm.trans hI)
      · have hy' : y∈Icc rL u₀ := ⟨(lt_of_not_ge hY).le,(lt_of_not_ge hZ).le⟩
        have hEq : G y=c y := hG.restrictions.2.1 hy'
        exact hGC y hy' (hEq.symm.trans hI)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_complete_stopped_bank_disjoint_K
