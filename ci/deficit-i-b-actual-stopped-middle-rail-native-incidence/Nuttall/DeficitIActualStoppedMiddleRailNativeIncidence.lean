import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation LensHorizontalOverlap LensPhysicalOrientation LensGlobalBlend
noncomputable section

/-- The true stopped rail at any closed middle height, including
both old-chart splices, belongs to the very same seven-label native
lip package used by the operator. No new choice of source. -/
theorem actual_stopped_middle_rail_mem_native_lip
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (Mlip : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (Lip : Bool → Set ℂ) (χ : ℝ→ℝ) (ρ : ℝ) (right : Bool) {stopL stopU : ℝ}
    (hLip : Lip right =
      (d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
        ⋃ i, (Mlip right i).closedSource) :
    let w := d8AxisFixedWidth Q
    let ZL := (E false).chart.Z
    let ZU := (E true).chart.Z
    let yL := (ZL (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn ZU) (-(Q.t₀:ℂ))).im
    let gL := joinedPhysical (yL+w) (yL+4*w) (yL+2*w) w ρ right χ
      (d8ActualOldHorizontalBank Q ZL false right ρ)
    let gU := fun y : ℝ => joinedPhysical (yU+w) (yU+4*w) (yU+2*w) w ρ right
      (fun t => χ (-t)) (fun t => d8ActualOldHorizontalBank Q ZU true right ρ (-t)) (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8StoppedLipLabelCarriers (Mlip right) ZL ZU ρ Q.c₁ Q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU
      (yL+w) (yL+4*w) (-(yU+4*w)) (-(yU+w)) →
    D8LipMiddleData gL c gU (yL+w) (yL+4*w) (-(yU+4*w)) (-(yU+w)) →
    ∀ y ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      cartPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right y) y ∈ Lip right := by
  intro w ZL ZU yL yU gL gU c hLabels hData y hy
  have hUnion := hLabels.middle_closedSources_eq_graph hData
  have hy' : y∈Icc (yL+w) (-(yU+w)) := by
    change yL+w≤y ∧ y≤-yU-w at hy
    exact ⟨hy.1,by linarith only [hy.2]⟩
  have hMem : cartPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right y) y ∈
      graphPoint (d8LipMiddleAbscissa (yL+4*w) (-(yU+4*w)) gL c gU) '' Icc (yL+w) (-(yU+w)) :=
    ⟨y,hy',by
      simp only [d8ActualStoppedLensMiddleAbscissa, w,ZL,ZU,yL,yU,gL,gU,c,
        graphPoint,cartPoint,mul_comm (y : ℂ) I]⟩
  rw [←hUnion] at hMem
  obtain ⟨i,hi⟩ := mem_iUnion.mp hMem
  rw [hLip]
  exact Or.inr (mem_iUnion_of_mem (Sum.inr i : D8StoppedLipParent) hi)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_middle_rail_mem_native_lip
