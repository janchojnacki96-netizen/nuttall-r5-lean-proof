import Nuttall.DeficitICauchyActualWholeStoppedBankOffAuxK
import Nuttall.DeficitICauchyActualFixedWindowOffsetsFromK

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot
open LensEndpointAngles LensPhysicalOrientation LensActualEndpointSupport LensHorizontalOverlap
open LensCommonCollar LensGlobalBlend
noncomputable section

/-- Actual fixed-window instantiation: the complete true opened
bank, with the exact E/M parent labels and exact splices, avoids K.
After same-chart full-slit C inputs, no clearance premise is needed
for either radial portion or any of the three height pieces. -/
theorem d8_actual_fixed_window_complete_bank_off_K
    {q : Scales} (E : Bool→CauchyLensEndpointAssemblyData) (right : Bool)
    (M : D8StoppedLipParent→CauchyAnalyticSource) (Lip : Set ℂ)
    {AL AU : ℂ} {FL FL₁ FL₂ FU FU₁ FU₂ ZL ZL₁ ZU ZU₁ : ℂ→ℂ}
    (DL : Chart q AL FL FL₁ FL₂ ZL ZL₁ (-1)) (DU : Chart q AU FU FU₁ FU₂ ZU ZU₁ 1)
    {ρ stopL stopU b : ℝ} {χ : ℝ→ℝ}
    (hρ : ρ∈Ioc 0 q.ρmax) (hSmall : 2*q.c₁≤q.C₁)
    (hχL : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (ZL (-(t:ℂ))).im=ZL (-(t:ℂ)))
    (hχU : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (ZU (-(t:ℂ))).im=ZU (-(t:ℂ)))
    (hZL : (E false).chart.Z=ZL) (hZU : (E true).chart.Z=ZU)
    (hStopL : ((E false).collar (endpointLensUpper false right)).stop=q.C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true right)).stop=q.C₁*ρ)
    (hL : stopL∈Ioo q.lower q.upper) (hU : stopU∈Ioo q.lower q.upper)
    (hEndL : 2*(q.C₁*ρ)≤stopL) (hEndU : 2*(q.C₁*ρ)≤stopU)
    (hSlitL : ∀ l∈closedBall (0:ℂ) q.S, l∈Complex.slitPlane → ZL l∉curvedCut b χ)
    (hSlitU : ∀ l∈closedBall (0:ℂ) q.S, l∈Complex.slitPlane → ZU l∉curvedCut b χ)
    (hLip : Lip=((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
      ⋃ j, (M j).closedSource)) :
    let w := d8AxisFixedWidth q
    let yL := (ZL (-(q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn ZU) (-(q.t₀:ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q ZL false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q ZU true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8LipMiddleData gL c gU lL rL (-rU) (-lU) →
    D8StoppedLipLabelCarriers M ZL ZU ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL (-rU) (-lU) →
    Disjoint Lip (curvedCut b χ) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU c hG hLabel
  have hC : 0<q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hM : 0<q.M := by unfold Scales.M; linarith only [q.U_pos,q.μ_pos]
  have hδ : 0<min (q.c₁*ρ/q.M) ρ :=
    lt_min (div_pos (mul_pos q.c₁_pos hρ.1) hM) hρ.1
  have hS : q.upper<q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hLo := d8_actual_lower_joined_fixed_window_offset_K DL hχL hρ right
  have hUp := d8_actual_upper_joined_fixed_window_offset_K DU hχU hρ right
  have hGL (y : ℝ) (hy : y∈Icc lL rL) : gL y≠χ y := by
    intro he
    have H : min (q.c₁*ρ/q.M) ρ ≤ sideSign right*(gL y-χ y) := hLo y hy
    rw [he,sub_self,mul_zero] at H
    exact (not_le_of_gt hδ) H
  have hGU (y : ℝ) (hy : y∈Icc (-rU) (-lU)) : gU y≠χ y := by
    intro he
    have H : min (q.c₁*ρ/q.M) ρ ≤ sideSign right*(gU y-χ y) := hUp y hy
    rw [he,sub_self,mul_zero] at H
    exact (not_le_of_gt hδ) H
  have hGC (y : ℝ) (_ : y∈Icc rL (-rU)) : c y≠χ y := by
    intro he
    change χ y+sideSign right*ρ=χ y at he
    have h : sideSign right*ρ=0 := by linarith only [he]
    exact (mul_ne_zero (by cases right <;> simp [sideSign]) hρ.1.ne') h
  exact d8_actual_complete_stopped_bank_disjoint_K E right M Lip hLabel hG hLip
    hZL hZU hStopL hStopU hρ.1 q.c₁_pos hC hSmall hEndL hEndU
    (hL.2.trans hS).le (hU.2.trans hS).le hSlitL hSlitU hGL hGC hGU

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_fixed_window_complete_bank_off_K
