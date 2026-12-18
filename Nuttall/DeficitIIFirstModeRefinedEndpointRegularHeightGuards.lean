import Nuttall.DeficitIActualRefinedEndpointProfileRegularAdmission
import Nuttall.DeficitIIFirstModeExactNativeParallelChildProbe

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
noncomputable section
set_option autoImplicit false

/-- The selected height excludes all marked endpoint contacts. The exact
native source at the height-inverse point has both strict disk clearances
and the actual endpoint selector height. -/
theorem firstMode_refined_endpoint_point_regular_height_guards
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M)
    {L F F₁ F₂ : ℂ→ℂ} {dlo dhi ρ b : ℝ} (tip right : Bool)
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip F F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, F z=L (z-(E tip).chart.tip))
    (hD : (E tip).chart.Z=D.Z)
    (hr : (E tip).ρ=ρ)
    (hdhi : 0<dhi) (hDhi : 2*dhi≤Q.C₁)
    (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hTips : 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hDepth : Q.V*Q.S≤b) (hOpp : (E (!tip)).ρ<b)
    (stop : Bool→Bool→ℝ)
    (hTurn : 2*(Q.C₁*ρ) ≤ Q.S)
    (hStop : stop tip right ≤ Q.S)
    (hStopLo : 2*(Q.C₁*ρ) ≤ stop tip right)
    (hStopY : (D.Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
      d8ActualStoppedLensSeam E Q tip)
    {gL c gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hCollarStop : ((E tip).collar (endpointLensUpper tip right)).stop = Q.C₁*ρ)
    (piece : Option Bool) (marks : Set ℝ)
    (hMarks : actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop⊆marks)
    (j : D8StoppedArcIndex E M RR)
    (hParent : j.1=actualEndpointProfileParent tip right piece) {z : ℂ}
    (hY : z.im∉marks) (h0 : (0:ℝ) ∈ marks) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M RR) j
    z∈A.closedSource →
    z.im ≠ 0 ∧
    (∀ k, (E k).ρ<‖z-(E k).chart.tip‖) ∧
    (if tip then d8ActualStoppedLensSeam E Q true<z.im else z.im<d8ActualStoppedLensSeam E Q false) := by
  intro A hz
  obtain ⟨_,_,_,_,hOut,hSide⟩ :=
    actual_refined_endpoint_profile_regular_admission E Q M RR tip right D C hF hD hr
      hdhi hDhi hSmall hTiny hTips hDepth hOpp stop hTurn hStop hStopLo hStopY
      N hCollarStop piece marks hMarks j hParent hY hz
  exact ⟨fun h => hY (h.symm ▸ h0),hOut,hSide⟩

end
end Nuttall.DeficitII
