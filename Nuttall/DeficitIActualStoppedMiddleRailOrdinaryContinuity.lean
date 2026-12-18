import Nuttall.DeficitICauchyActualUpperRegularGraph
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Filter LensCommonCollar LensHorizontalOverlap LensGlobalBlend
open scoped Topology
noncomputable section

set_option maxHeartbeats 2500000 in
/-- The stock same-chart middle rails are continuous even at the
two stopped lens heights (ordinary, not within the middle strip).
At the internal splice/central joins the blend has already become
the literal central translate on an open overlap. -/
theorem actual_stopped_middle_rail_continuousAt
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    {Fₗ Fₗ₁ Fₗ₂ Zₗ₁ Fᵤ Fᵤ₁ Fᵤ₂ Zᵤ₁ : ℂ→ℂ}
    (DL : Chart Q (E false).chart.tip Fₗ Fₗ₁ Fₗ₂ (E false).chart.Z Zₗ₁ (-1))
    (DU : Chart Q (E true).chart.tip Fᵤ Fᵤ₁ Fᵤ₂ (E true).chart.Z Zᵤ₁ 1)
    {χ : ℝ→ℝ} {ρ y : ℝ} (hρ : ρ∈Ioc 0 Q.ρmax) (right : Bool)
    (hχL : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ (((E false).chart.Z (-(t:ℂ))).im)=(E false).chart.Z (-(t:ℂ)))
    (hχU : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ (((E true).chart.Z (-(t:ℂ))).im)=(E true).chart.Z (-(t:ℂ)))
    (hy : y ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true))
    (hχ : ContinuousAt χ y) :
    let w := d8AxisFixedWidth Q
    let yL := ((E false).chart.Z (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im
    yL+4*w < -(yU+4*w) →
    ContinuousAt (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right) y := by
  intro w yL yU hCentral
  let lL := yL+w
  let lU := yU+w
  let rL := yL+4*w
  let rU := yU+4*w
  let aL := yL+2*w
  let aU := yU+2*w
  let xL := d8ActualOldHorizontalBank Q (E false).chart.Z false right ρ
  let xU := fun t => d8ActualOldHorizontalBank Q (E true).chart.Z true right ρ (-t)
  let gLower := joinedPhysical lL rL aL w ρ right χ xL
  let gUpperRef := joinedPhysical lU rU aU w ρ right (fun t => χ (-t)) xU
  let gUpper := fun t : ℝ => gUpperRef (-t)
  let c := fun t => χ t+sideSign right*ρ
  let g := d8LipMiddleAbscissa rL (-rU) gLower c gUpper
  change ContinuousAt g y
  have hw := d8AxisFixedWidth_admissible Q
  have hL := d8Chart_axisWidthGuard DL hw.1 hw.2
  have hU := d8Chart_axisWidthGuard (d8Chart_conjugate DU) hw.1 hw.2
  simp only [neg_neg,one_mul] at hL hU
  have hyl : lL≤y := hy.1
  have hyu : y≤-lU := by
    have ht : y≤-yU-w := hy.2
    dsimp only [lU]
    linarith only [ht]
  have LC : ∀ z∈Icc lL rL, ContinuousAt gLower z := by
    intro z hz
    have hz' : z∈Ioo yL (((E false).chart.Z (-(Q.t₁:ℂ))).im) :=
      ⟨(show yL<lL from hL.1).trans_le hz.1,hz.2.trans_lt (show rL<_ from hL.2.2.2.1)⟩
    exact (d8ActualReference_axisBandHasDerivAt DL hχL hρ right z hz').1.continuousAt
  have UC : ∀ z∈Icc (-rU) (-lU), ContinuousAt gUpper z := by
    intro z hz
    have hzL : lU≤-z := by linarith only [hz.2]
    have hzU : -z≤rU := by linarith only [hz.1]
    have hz' : -z∈Ioo yU (((d8ConjugateChartFn (E true).chart.Z)
        (-(Q.t₁:ℂ))).im) :=
      ⟨(show yU<lU from hU.1).trans_le hzL,hzU.trans_lt (show rU<_ from hU.2.2.2.1)⟩
    have hGUr : ContinuousAt gUpperRef (-z) :=
      (d8ActualUpperReference_axisBandHasDerivAt DU hχU hρ right (-z) hz').1.continuousAt
    have hNeg : ContinuousAt (fun z : ℝ => -z) z := continuous_neg.continuousAt
    exact hGUr.tendsto.comp hNeg.tendsto
  have cC : ContinuousAt c y := hχ.add continuousAt_const
  have hCenterL : aL+w<rL := hL.2.2.1
  have hCenterU : aU+w<rU := hU.2.2.1
  by_cases hBelow : y<rL
  · have hEq : g =ᶠ[𝓝 y] gLower := by
      filter_upwards [Iio_mem_nhds hBelow] with t ht
      change t < rL at ht
      simp only [g,d8LipMiddleAbscissa,if_pos ht.le]
    change Tendsto g (𝓝 y) (𝓝 (g y))
    rw [hEq.eq_of_nhds]
    exact (LC y ⟨hyl,hBelow.le⟩).tendsto.congr' hEq.symm
  by_cases hAbove : -rU<y
  · have hEq : g =ᶠ[𝓝 y] gUpper := by
      filter_upwards [Ioi_mem_nhds hAbove] with t ht
      change -rU < t at ht
      have hLT : rL < -rU := hCentral
      have hn : ¬ t ≤ rL := not_le_of_gt (hLT.trans ht)
      simp only [g,d8LipMiddleAbscissa,if_neg hn,if_pos ht.le]
    change Tendsto g (𝓝 y) (𝓝 (g y))
    rw [hEq.eq_of_nhds]
    exact (UC y ⟨hAbove.le,hyu⟩).tendsto.congr' hEq.symm
  have hLO : aL+w<y := hCenterL.trans_le (le_of_not_gt hBelow)
  have hUP : y< -(aU+w) := (le_of_not_gt hAbove).trans_lt (neg_lt_neg hCenterU)
  have hEq : g =ᶠ[𝓝 y] c := by
    filter_upwards [Ioi_mem_nhds hLO,Iio_mem_nhds hUP] with t htL htU
    change aL+w < t at htL
    change t < -(aU+w) at htU
    by_cases hLeft : t≤rL
    · simp only [g,d8LipMiddleAbscissa,if_pos hLeft]
      exact joinedPhysical_eq_right right hw.1 (show lL<aL from hL.2.1) htL.le
    · by_cases hRight : -rU≤t
      · simp only [g,d8LipMiddleAbscissa,if_neg hLeft,if_pos hRight]
        have ht : aU+w≤-t := by linarith only [htU]
        simpa only [gUpper,gUpperRef,c,neg_neg] using
          (joinedPhysical_eq_right (ρ:=ρ) (χ:=fun u => χ (-u)) (x:=xU) right hw.1
            (show lU<aU from hU.2.1) ht)
      · simp only [g,d8LipMiddleAbscissa,if_neg hLeft,if_neg hRight]
  change Tendsto g (𝓝 y) (𝓝 (g y))
  rw [hEq.eq_of_nhds]
  exact cC.tendsto.congr' hEq.symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_middle_rail_continuousAt
