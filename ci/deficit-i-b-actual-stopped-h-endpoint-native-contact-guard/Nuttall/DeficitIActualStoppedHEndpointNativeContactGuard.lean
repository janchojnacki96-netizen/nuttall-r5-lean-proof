import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology
noncomputable section

set_option maxHeartbeats 3000000 in
/-- The exact exterior hLoc angular guard from the actual native
bank certificate. The original collar radius and the actual parallel
stop at the middle graph are used without selecting another source. -/
theorem actual_stopped_endpoint_angle_contact_in_literal_lip
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ : Bool→ℂ→ℂ)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource) (Lip : Bool→Set ℂ)
    {ρ : ℝ} (χ : ℝ→ℝ) (right : Bool)
    {stopL stopU : ℝ} {gL c gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (MM right) (E false).chart.Z (E true).chart.Z ρ Q.c₁ Q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hLip : Lip right =
      (d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
        ⋃ i, (MM right i).closedSource)
    (hL : lL = d8ActualStoppedLensSeam E Q false)
    (hU : u₁ = d8ActualStoppedLensSeam E Q true)
    (hStopL : ((E false).collar (endpointLensUpper false right)).stop = Q.C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true right)).stop = Q.C₁*ρ)
    (hParL : stopL∈Ioo Q.lower Q.upper ∧ 2*(Q.C₁*ρ)<stopL ∧
      (E false).chart.Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper false right) stopL)=graphPoint gL lL)
    (hParU : stopU∈Ioo Q.lower Q.upper ∧ 2*(Q.C₁*ρ)<stopU ∧
      (E true).chart.Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper true right) stopU)=graphPoint gU u₁)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (D tip).Z=(E tip).chart.Z)
    (hRadius : ∀ tip, (E tip).ρ=ρ)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁) (hdhi : ∀ tip, 0<dhi tip)
    (start : Bool→ℝ)
    (hStart : ∀ tip, start tip∈Icc 0 Q.S ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) (start tip))-(E tip).chart.tip‖=ρ)
    (hFrame : ∀ tip, ((E tip).collar (endpointLensUpper tip right)).start = start tip)
    (tip : Bool) {w : ℂ}
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im<d8ActualStoppedLensSeam E Q false)
    (hDisk : (E tip).ρ ≤ ‖w-(E tip).chart.tip‖)
    (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hArg : (F tip w).arg=endpointSignedLipAngle tip right
      (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2)) :
    w ∈ Lip right := by
  let side := endpointLensUpper tip right
  let st := ((E tip).collar side).start
  let en := if tip then stopU else stopL
  have hs₀ : 0 ≤ st := by
    change 0≤((E tip).collar (endpointLensUpper tip right)).start
    rw [hFrame tip]
    exact (hStart tip).1.1
  have hs₁ : st ≤ Q.C₁*ρ := by
    have hO := ((E tip).collar side).regular.ordered
    change ((E tip).collar (endpointLensUpper tip right)).start ≤
      ((E tip).collar (endpointLensUpper tip right)).stop at hO
    change ((E tip).collar (endpointLensUpper tip right)).start ≤ Q.C₁*ρ
    cases tip
    · exact by simpa only [hStopL] using hO
    · exact by simpa only [hStopU] using hO
  have hExit : ‖(D tip).Z (lensRay side st)-(E tip).chart.tip‖=ρ := by
    change ‖(D tip).Z (lensRay (endpointLensUpper tip right)
      (((E tip).collar (endpointLensUpper tip right)).start))-(E tip).chart.tip‖=ρ
    rw [hFrame tip]
    exact (hStart tip).2
  have hS : Q.upper < Q.S := by unfold LensCommonCollar.Scales.upper; linarith only [Q.t₁_lt_S]
  have he₀ : 2*(Q.C₁*ρ) ≤ en := by
    cases tip
    · exact hParL.2.1.le
    · exact hParU.2.1.le
  have he₁ : en ≤ Q.S := by
    cases tip
    · exact (hParL.1.2.trans hS).le
    · exact (hParU.1.2.trans hS).le
  have hEnd : ((D tip).Z (lensHorizontal (Q.c₁*ρ) side en)).im=d8ActualStoppedLensSeam E Q tip := by
    rw [hZ tip]
    cases tip
    · change ((E false).chart.Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper false right) stopL)).im=_
      rw [hParL.2.2,←hL]
      simp [graphPoint,Complex.mul_im]
    · change ((E true).chart.Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper true right) stopU)).im=_
      rw [hParU.2.2,←hU]
      simp [graphPoint,Complex.mul_im]
  have hR : ρ ≤ ‖w-(E tip).chart.tip‖ := by rw [←hRadius tip]; exact hDisk
  rw [hLip]
  exact actual_endpoint_angular_equality_mem_stopped_native_lip E Q F N G hStopL hStopU tip
    (D tip) (C tip) (hZ tip) hρ hSmall (hdhi tip) hIn hR hHeight hArg hs₀ hs₁ hExit he₀ he₁ hEnd

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_endpoint_angle_contact_in_literal_lip
