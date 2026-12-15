import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport TruncatedDeformation
noncomputable section

/-- A point on the literal middle rail lies on one of the very same
indexed native pieces. Only the exact rail parametrization is transported. -/
theorem actual_stopped_middle_point_mem_native_lip_of_indexed
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    {M : D8StoppedLipParent → CauchyAnalyticSource}
    {ρ stopL stopU : ℝ} {bank : Bool}
    {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers M (E false).chart.Z (E true).chart.Z ρ Q.c₁ Q.C₁ stopL stopU
      (endpointLensUpper false bank) (endpointLensUpper true bank) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hL : lL = d8ActualStoppedLensSeam E Q false)
    (hU : u₁ = d8ActualStoppedLensSeam E Q true)
    {χ : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true))
    (hRail : d8ActualStoppedLensMiddleAbscissa E Q ρ χ bank y = d8LipMiddleAbscissa rL u₀ gL c gU y) :
    cartPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ bank y) y ∈
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M j).closedSource := by
  have hGraph : graphPoint (d8LipMiddleAbscissa rL u₀ gL c gU) y ∈
      ⋃ i : Option Bool, (M (.inr i)).closedSource := by
    rw [N.middle_closedSources_eq_graph G]
    exact ⟨y,by simpa only [hL,hU] using hy,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hGraph
  have hp : cartPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ bank y) y =
      graphPoint (d8LipMiddleAbscissa rL u₀ gL c gU) y := by
    apply Complex.ext
    · simp [graphPoint,cartPoint_re, Complex.add_re, Complex.mul_re, hRail]
    · simp [graphPoint,cartPoint_im, Complex.add_im, Complex.mul_im]
  exact Or.inr (mem_iUnion_of_mem (.inr i) (hp.symm ▸ hi))

/-- The angular incidence used in the stopped row can be read from
the indexed bank and the endpoint exit data. Its coordinate is the
indexed chart, not a second choice of either radial or axial stop. -/
theorem actual_stopped_endpoint_angle_mem_native_lip_of_indexed
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    {M : D8StoppedLipParent → CauchyAnalyticSource}
    {ρ stopL stopU : ℝ} {bank : Bool}
    {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers M (E false).chart.Z (E true).chart.Z ρ Q.c₁ Q.C₁ stopL stopU
      (endpointLensUpper false bank) (endpointLensUpper true bank) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hStop : ∀ tip : Bool, ((E tip).collar (endpointLensUpper tip bank)).stop = Q.C₁*ρ)
    (tip : Bool) {L F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hZ : D.Z = (E tip).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hdhi : 0 < dhi) (hR : (E tip).ρ = ρ)
    {w : ℂ} (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hDisk : (E tip).ρ ≤ ‖w-(E tip).chart.tip‖)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hArg : (F tip w).arg = endpointSignedLipAngle tip bank
      (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2)) :
    let side := endpointLensUpper tip bank
    let start := ((E tip).collar side).start
    let stop := if tip then stopU else stopL
    start ∈ Icc 0 (Q.C₁*ρ) →
    ‖(E tip).chart.Z (lensRay side start)-(E tip).chart.tip‖ = ρ →
    stop ∈ Icc (2*(Q.C₁*ρ)) Q.S →
    ((E tip).chart.Z (lensHorizontal (Q.c₁*ρ) side stop)).im = d8ActualStoppedLensSeam E Q tip →
    w ∈ (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
      ⋃ j, (M j).closedSource := by
  intro side start stop hStart hExit hEnd hY
  exact actual_endpoint_angular_equality_mem_stopped_native_lip E Q F N G (hStop false) (hStop true)
    tip D C hZ hρ hSmall hdhi hIn (hR ▸ hDisk) hHeight hArg
    hStart.1 hStart.2 (by simpa only [hZ] using hExit) hEnd.1 hEnd.2 (by simpa only [hZ] using hY)

end
end Nuttall.DeficitI
