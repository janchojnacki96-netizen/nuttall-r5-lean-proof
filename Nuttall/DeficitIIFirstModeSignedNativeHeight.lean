import Nuttall.DeficitIActualNativeHeightFinitePullback
import Nuttall.DeficitIActualNativeObliqueCollarFiniteAnchor

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI LensCommonCollar LensEndpointAngles EndpointPositivity PhaseGraphSlope AnalyticEndpointChart
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Pullbacks of finite horizontal levels in exact native arclength
for the signed cut. The suitable input on each oblique collar is a
nonhorizontal velocity on the same analytic chart, not positivity of
the real part of its endpoint. -/
theorem firstMode_stopped_native_finite_height_of_signed_anchors
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    (hSeed : ∀ tip side : Bool, ∃ t : ℝ, t ∈ Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity side t).im ≠ 0)
    (hStop : ∀ tip k, ((E tip).collar k).stop < (E tip).chart.R)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let FinHit := fun j => ((A j).support ∩ (fun t => ((A j).point t).im) ⁻¹' Levels).Finite
    let ParentGraph := fun p : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ→ℝ, ∀ z∈(d8StoppedContourSource E M p).closedSource, z.re=x z.im
    (∀ bank tip i,
      FinHit ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩) →
    (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
    (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
    ∀ j, FinHit j := by
  intro RR A FinHit ParentGraph hTurn hParallel hMiddle j
  have hGraph (j : D8StoppedArcIndex E M R) (hj : ParentGraph j.1) : FinHit j := by
    obtain ⟨x,hx⟩ := hj
    apply actual_native_graph_cell_finite_height_pullback E M R j x hLevels
    intro s hs
    have hMem : (A j).point s∈(A j).closedSource := subset_closure (mem_image_of_mem _ hs)
    exact hx _ ((RR j.1).source_subset_parent j.2 hMem)
  rcases j with ⟨p,i⟩
  rcases p with ⟨tip,g⟩|⟨bank,g⟩
  · rcases g with k|k
    · exact actual_native_circle_cell_finite_height_pullback E M R tip k hLevels i
    · cases k with
      | some k =>
        change ((((E tip).analyticSource (Sum.inr (some k))).support) ∩
          (fun t => (((E tip).analyticSource (Sum.inr (some k))).point t).im) ⁻¹' Levels).Finite
        obtain ⟨r,hr,hV⟩ := hSeed tip ((E tip).collar k).side
        exact actual_oblique_collar_finite_height_pullback_of_anchor
          (E tip) k (hStop tip k) hr hV hLevels
      | none =>
        apply actual_native_graph_cell_finite_height_pullback E M R
          ⟨Sum.inl (tip,Sum.inr none),i⟩ (fun _ => (E tip).chart.tip.re) hLevels
        intro s hs
        let id : CauchyLensEndpointPiece := Sum.inr none
        have hs' : s∈(E tip).support id :=
          (E tip).analyticSource_support id ▸ hs
        have he := (E tip).analyticSource_point id hs'
        change ((E tip).analyticSource id).point s=(E tip).outRay s at he
        change (((E tip).analyticSource id).point s).re=(E tip).chart.tip.re
        rw [he]
        cases tip <;> simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,
          Complex.add_re,Complex.mul_re,Complex.mul_im]
  · rcases g with ⟨tip,isParallel⟩|k
    · cases isParallel
      · exact hTurn bank tip i
      · exact hGraph _ (hParallel bank tip)
    · exact hGraph _ (hMiddle bank k)

/-- The exact parent and refined closed carriers give the same enlarged
set of possible singular points. This preserves the old source and
both internal Airy interface families. -/
theorem firstMode_off_refined_native_iff_off_parent
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (K U L : Set ℂ) (z : ℂ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    z ∉ ((⋃ j, (A j).closedSource) ∪ K) ∪ (L ∪ U) ↔
      z ∉ ((⋃ j, (d8StoppedContourSource E M j).closedSource) ∪ K) ∪ (L ∪ U) := by
  dsimp only
  rw [CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M R)]

end
end Nuttall.DeficitII
