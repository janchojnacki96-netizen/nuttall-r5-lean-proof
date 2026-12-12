import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip
import Nuttall.DeficitICauchyPhysicalNativeRefinement
import Nuttall.DeficitICauchyDirectedStoppedContour

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport
noncomputable section

/-- Literal physical angular threshold on the very same refined
native sources used by D9. It is not an independent model arc. -/
theorem actual_endpoint_angular_equality_mem_refined_stopped_source
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ρ stopL stopU : ℝ} (right : Bool)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z ρ Q.c₁ Q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hStopL : ((E false).collar (endpointLensUpper false right)).stop = Q.C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true right)).stop = Q.C₁*ρ)
    (tip : Bool) {L F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hZ : D.Z = (E tip).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : 0 < dhi)
    {w : ℂ} (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hDisk : ρ ≤ ‖w-(E tip).chart.tip‖)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hArg : (F tip w).arg = endpointSignedLipAngle tip right
      (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2)) :
    let side := endpointLensUpper tip right
    let start := ((E tip).collar side).start
    let stop := if tip then stopU else stopL
    0 ≤ start → start ≤ Q.C₁*ρ →
    ‖D.Z (lensRay side start)-(E tip).chart.tip‖ = ρ →
    2*(Q.C₁*ρ) ≤ stop → stop ≤ Q.S →
    (D.Z (lensHorizontal (Q.c₁*ρ) side stop)).im = d8ActualStoppedLensSeam E Q tip →
    w ∈ ⋃ j, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource := by
  intro side start stop hStart₀ hStart₁ hExit hPar₀ hPar₁ hStopY
  have hMem := actual_endpoint_angular_equality_mem_stopped_native_lip
    E Q F N G hStopL hStopU tip D C hZ hρ hSmall hdhi hIn hDisk hHeight hArg
    hStart₀ hStart₁ hExit hPar₀ hPar₁ hStopY
  have hPar : (⋃ j, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource) =
      ⋃ j, (d8StoppedContourSource E M j).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M R)
  rw [hPar,d8StoppedContour_closedSources_eq E M Lip hLip]
  apply Or.inr
  apply mem_iUnion_of_mem right
  rw [hLip right]
  exact hMem

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_angular_equality_mem_refined_stopped_source
