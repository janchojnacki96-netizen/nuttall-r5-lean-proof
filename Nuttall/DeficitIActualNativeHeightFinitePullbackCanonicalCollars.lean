import Nuttall.DeficitIActualNativeHeightFinitePullback
import Nuttall.DeficitIActualCanonicalObliqueCollarFinitePullback

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensEndpointAngles EndpointPositivity PhaseGraphSlope AnalyticEndpointChart
open scoped Topology
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Finite preimages in literal native arclength on all stopped source
pieces. An oblique collar need not be a height graph: use finite
canonical analytic-height preimages on its exact native source. -/
theorem actual_stopped_native_finite_height_pullback_with_canonical_collars
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    {a b u h R₀ ε ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R₀)
    (he : 0 < ε) (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hTip : (E true).chart.tip=endpointPoint a b 1)
    (hStop : ∀ tip k, ((E tip).collar k).stop<(E tip).chart.R)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let Aupper := endpointPoint a b 1
    let Hupper := endpointH (2*(Aupper-(a:ℂ))) (endpointFactor b 1)
      (fun ξ => phaseM u h R₀ ε (Aupper+ξ))
    let Alower := endpointPoint a b (-1)
    let Hlower := endpointH (2*(Alower-(a:ℂ))) (endpointFactor b (-1))
      (fun ξ => phaseM u h R₀ ε (Alower+ξ))
    let κ := (Real.pi:ℂ)*I
    ∀ (U : PhysicalEndpointInverseCertificate Aupper (chartL Hupper κ) ru su dloU dhiU KU)
      (L : PhysicalEndpointInverseCertificate Alower (chartL Hlower (-κ)) rl sl dloL dhiL KL),
    (E true).chart.Z = U.Z → (E false).chart.Z = L.Z →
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
  intro Aupper Hupper Alower Hlower κ U L hU hL RR A FinHit ParentGraph hTurn hParallel hMiddle j
  have hCollar := actual_canonical_oblique_collars_finite_height_and_stationary
    E ha hb hu hh hR he hsu hsl hrl hTip hStop U L hU hL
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
        exact (hCollar tip k).2.2 Levels hLevels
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


end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_finite_height_pullback_with_canonical_collars
