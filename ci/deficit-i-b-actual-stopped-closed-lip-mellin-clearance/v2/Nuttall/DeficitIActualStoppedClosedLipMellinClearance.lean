import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitIPhysicalCutClearance

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensActualEndpointSupport
  LensHorizontalOverlap LensPhysicalOrientation PhysicalCutClearance
noncomputable section

/-- The same model-plus-middle tube hypotheses as the actual D10
boundary constructor give pointwise Mellin clearance on the whole
closed physical opened lip. No small-radius estimate is applied to
the long parallel section. -/
theorem actual_stopped_closed_lip_mellin_clearance
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    {a b δ Kmax d ρ MTube : ℝ} {χ : ℝ → ℝ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (CurvedRoot.curvedCut b χ))
    (hρ : 0 ≤ ρ) (right : Bool) (stop : Bool → Bool → ℝ)
    {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hStop : ∀ tip, ((E tip).collar (endpointLensUpper tip right)).stop = Q.C₁*ρ)
    (htModel : ∀ tip, ∀ z∈modelSupport ρ Q.c₁ Q.C₁
      ((E tip).collar (endpointLensUpper tip right)).start (stop tip right) (endpointLensUpper tip right),
      (E tip).chart.Z z ∈ physicalCutTube (CurvedRoot.curvedCut b χ) (MTube*ρ))
    (htMiddle : ∀ z∈graphPoint (d8LipMiddleAbscissa rL u₀ gL c gU) '' Icc lL u₁,
      z ∈ physicalCutTube (CurvedRoot.curvedCut b χ) (MTube*ρ))
    {w : ℂ} (hw : w∈((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
      ⋃ j, (M right j).closedSource)) :
    128 < d*w.re := by
  have hU := N.physical_lip_union_eq_model_middle G E rfl rfl (hStop false) (hStop true)
  dsimp only at hU
  rw [hU] at hw
  have hT : w ∈ physicalCutTube (CurvedRoot.curvedCut b χ) (MTube*ρ) := by
    rcases hw with (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)|hm
    · exact htModel false z hz
    · exact htModel true z hz
    · exact htMiddle w hm
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    (HT.tube_disk_pointwise w hT w (mem_closedBall_self hρ)).1

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_closed_lip_mellin_clearance
