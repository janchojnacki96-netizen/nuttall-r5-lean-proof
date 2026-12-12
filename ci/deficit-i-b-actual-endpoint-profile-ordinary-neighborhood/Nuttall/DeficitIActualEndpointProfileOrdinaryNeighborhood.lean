import Nuttall.DeficitIActualEndpointAngularEqualityRefinedStoppedSource
import Nuttall.DeficitIActualStoppedEndpointProfileThresholdContinuity

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport
open scoped Topology
noncomputable section

/-- Put the two actual angular threshold incidences and both continuous
angular functions on one ordinary neighborhood of a regular endpoint
edge. The threshold incidences are in the literal refined sources. -/
theorem actual_endpoint_profile_ordinary_neighborhood
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ρ b : ℝ} {χ : ℝ → ℝ} (tip : Bool)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    {L F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, F tip z = L (z-(E tip).chart.tip))
    (hZ : D.Z = (E tip).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : 0 < dhi)
    (hAxis : ∀ t ∈ Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ right, let s := stop tip right
      2*(Q.C₁*ρ) ≤ s ∧ s ≤ Q.S ∧
      (D.Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam E Q tip)
    (hCollar : ∀ t right, ((E t).collar (endpointLensUpper t right)).stop = Q.C₁*ρ)
    (hEntrance : ∀ right, let s := ((E tip).collar (endpointLensUpper tip right)).start
      0 ≤ s ∧ s ≤ Q.C₁*ρ ∧
      ‖D.Z (lensRay (endpointLensUpper tip right) s)-(E tip).chart.tip‖ = ρ)
    (gL c gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (c right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (G : ∀ right, D8LipMiddleData (gL right) (c right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    {w : ℂ} (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hDisk : ρ < ‖w-(E tip).chart.tip‖)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hCore : ‖F tip w‖ ≠ Q.C₁*ρ) (hEnd : ‖F tip w‖ ≠ 2*(Q.C₁*ρ))
    (hOff : ∀ᶠ z in 𝓝 w, z ∉ CurvedRoot.curvedCut b χ) :
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let source := ⋃ j, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource
    ∃ U : Set ℂ, U∈𝓝 w ∧
      (∀ z∈U, ContinuousAt (fun v => (F tip v).arg) z ∧
        ContinuousAt (fun v => θ (‖F tip v‖^2)) z) ∧
      (∀ z∈U, ∀ right,
        (F tip z).arg = endpointSignedLipAngle tip right θ (‖F tip z‖^2) → z∈source) := by
  intro θ source
  have hFC (z : ℂ) (hz : ‖z-(E tip).chart.tip‖ < Q.R) : ContinuousAt (F tip) z := by
    have hz' : z∈closedBall (E tip).chart.tip Q.R := by
      rw [mem_closedBall,dist_eq_norm]
      exact hz.le
    have hEq : F tip = fun z => L (z-(E tip).chart.tip) := funext hF
    rw [hEq]
    exact ((D.forward z hz').1).continuousAt
  have hAt := hFC w hIn.1
  have hLoc : ∀ᶠ z in 𝓝 w, ‖z-(E tip).chart.tip‖ < Q.R :=
    ((continuous_id.sub continuous_const).norm.continuousAt : ContinuousAt
      (fun z : ℂ => ‖z-(E tip).chart.tip‖) w).eventually (Iio_mem_nhds hIn.1)
  have hDisk' : ∀ᶠ z in 𝓝 w, ρ < ‖z-(E tip).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt : ContinuousAt
      (fun z : ℂ => ‖z-(E tip).chart.tip‖) w).eventually (Ioi_mem_nhds hDisk)
  have hRad : ∀ᶠ z in 𝓝 w, ‖F tip z‖ < Q.S :=
    hAt.norm.eventually (Iio_mem_nhds hIn.2)
  have hCore' : ∀ᶠ z in 𝓝 w, ‖F tip z‖ ≠ Q.C₁*ρ :=
    hAt.norm.eventually (isOpen_compl_singleton.mem_nhds hCore)
  have hEnd' : ∀ᶠ z in 𝓝 w, ‖F tip z‖ ≠ 2*(Q.C₁*ρ) :=
    hAt.norm.eventually (isOpen_compl_singleton.mem_nhds hEnd)
  have hHeight' : ∀ᶠ z : ℂ in 𝓝 w,
      if tip then d8ActualStoppedLensSeam E Q true < z.im
      else z.im < d8ActualStoppedLensSeam E Q false := by
    cases tip
    · exact Complex.continuous_im.continuousAt.eventually (Iio_mem_nhds hHeight)
    · exact Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hHeight)
  let U := {z : ℂ | ‖z-(E tip).chart.tip‖ < Q.R ∧
    ‖F tip z‖ < Q.S ∧ ρ < ‖z-(E tip).chart.tip‖ ∧
    ‖F tip z‖ ≠ Q.C₁*ρ ∧ ‖F tip z‖ ≠ 2*(Q.C₁*ρ) ∧
    (if tip then d8ActualStoppedLensSeam E Q true < z.im
      else z.im < d8ActualStoppedLensSeam E Q false) ∧ z ∉ CurvedRoot.curvedCut b χ}
  refine ⟨U,?_,?_,?_⟩
  · filter_upwards [hLoc,hRad,hDisk',hCore',hEnd',hHeight',hOff] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  · intro z hz
    obtain ⟨h₁,h₂,_,h₄,h₅,_,h₇⟩ := hz
    have C' : Chart Q (E tip).chart.tip (F tip) F₁ F₂ (E tip).chart.Z D.Z₁ (sideSign tip) :=
      hZ ▸ C
    have hs := actual_endpoint_chart_slit_of_off_curvedCut E Q F tip C' hAxis ⟨h₁,h₂⟩ h₇
    exact ⟨(Complex.continuousAt_arg hs).comp (hFC z h₁),
      actual_stopped_endpoint_profile_threshold_continuousAt hρ.1 hSmall (F tip) (hFC z h₁) h₄ h₅⟩
  · intro z hz right he
    obtain ⟨h₁,h₂,h₃,_,_,h₆,_⟩ := hz
    obtain ⟨hStart0,hStart1,hExit⟩ := hEntrance right
    obtain ⟨hStop0,hStop1,hStopY⟩ := hStop right
    have hStopEq : (if tip then stop true right else stop false right) = stop tip right := by
      cases tip <;> rfl
    exact actual_endpoint_angular_equality_mem_refined_stopped_source E Q F M R right Lip hLip
      (N right) (G right) (hCollar false right) (hCollar true right) tip D C hZ hρ hSmall hdhi
      ⟨h₁,h₂⟩ h₃.le h₆ he hStart0 hStart1 hExit
      (by rw [hStopEq]; exact hStop0) (by rw [hStopEq]; exact hStop1)
      (by rw [hStopEq]; exact hStopY)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_profile_ordinary_neighborhood
