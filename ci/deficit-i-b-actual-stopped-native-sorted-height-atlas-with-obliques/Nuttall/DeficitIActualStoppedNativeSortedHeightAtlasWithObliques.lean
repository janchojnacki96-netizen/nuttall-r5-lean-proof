import Nuttall.DeficitIActualCanonicalObliqueCollarFinitePullback
import Nuttall.DeficitIActualNativeHeightFinitePullback
import Nuttall.DeficitIActualStoppedNativeSortedHeightAtlas

namespace Nuttall.DeficitI
open Complex Set Filter EndpointPositivity PhaseGraphSlope AnalyticEndpointChart
noncomputable section

/-- All actual oblique collar critical heights; each comes from the
same labelled physical source and native arclength tangent. -/
def d8StoppedActualObliqueCriticalHeights (E : Bool→CauchyLensEndpointAssemblyData) : Set ℝ :=
  ⋃ tip : Bool, ⋃ k : Bool,
    let C := (E tip).analyticSource (Sum.inr (some k))
    (fun s : ℝ => (C.point s).im) '' {s∈C.support | (C.tangent s).im=0}

set_option maxHeartbeats 1100000 in
/-- On the unchanged E/M/R atlas, both actual oblique stationary
families enter the one sorted event set. The resulting levels have
finite pullback on every original source, including collars whose
height need not be globally monotone. Turn inputs are genuine
native finite-fibre receipts, not replacement graph assumptions. -/
theorem actual_stopped_native_sorted_height_atlas_with_obliques
    {a b u h R₀ ε ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    (circle : Bool→ℝ) (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    {N NK : Set ℂ} (hN : N.Finite) (hNK : NK.Finite) {extra : Set ℝ} (hExtra : extra.Finite)
    (S : D8StoppedArcIndex E M R→Set ℝ) (hS : ∀ j, (S j).Finite)
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R₀)
    (he : 0 < ε) (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hTip : (E true).chart.tip=endpointPoint a b 1)
    (hStop : ∀ tip k, ((E tip).collar k).stop < (E tip).chart.R) :
    let A := endpointPoint a b 1
    let H := endpointH (2*(A-(a:ℂ))) (endpointFactor b 1) (fun ξ => phaseM u h R₀ ε (A+ξ))
    let Am := endpointPoint a b (-1)
    let Hm := endpointH (2*(Am-(a:ℂ))) (endpointFactor b (-1)) (fun ξ => phaseM u h R₀ ε (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    let RR := d8StoppedArcParents E M R
    let Native := CauchyPhysicalNativeCells.physicalSource RR
    let FHit := fun (Levels : Set ℝ) j =>
      ((Native j).support ∩ (fun t => ((Native j).point t).im) ⁻¹' Levels).Finite
    let ParentGraph := fun j : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ→ℝ, ∀ z∈(d8StoppedContourSource E M j).closedSource, z.re=x z.im
    let endpt := d8StoppedNativeHeightEndpoint E M R
    let Nodes := CauchyPhysicalNativeCells.contactNodes RR N
    let ex := extra ∪ d8StoppedActualObliqueCriticalHeights E
    let Levels := ex ∪ (Complex.im '' (Nodes∪NK)) ∪
      (range (fun j => ((Native j).point 0).im) ∪ range (fun j => ((Native j).point (endpt j)).im)) ∪
      (range (fun tip : Bool => ((E tip).outRay 0).im) ∪ ⋃ j, S j)
    ∀ (U : PhysicalEndpointInverseCertificate A (chartL H κ) ru su dloU dhiU KU)
      (L : PhysicalEndpointInverseCertificate Am (chartL Hm (-κ)) rl sl dloL dhiL KL),
      (E true).chart.Z = U.Z → (E false).chart.Z = L.Z →
      (∀ (Y : Set ℝ), Y.Finite → ∀ bank tip i,
        FHit Y ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩) →
      (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
      (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
      ∃ n : ℕ, ∃ y : Fin (n+1)→ℝ, StrictMono y ∧ range y=Levels ∧
        (∀ k : Fin n,
          (y k.castSucc+y k.succ)/2 ∈ Ioo (y k.castSucc) (y k.succ) ∧
          Disjoint (Ioo (y k.castSucc) (y k.succ)) Levels) ∧
        (∀ j, ((Native j).point 0).im∈range y ∧ ((Native j).point (endpt j)).im∈range y ∧
          S j⊆range y ∧ FHit (range y) j) ∧
        (∀ z∈Nodes∪NK, z.im∈range y) ∧ ex⊆range y := by
  intro A H Am Hm κ RR Native FHit ParentGraph endpt Nodes ex Levels U L hZU hZL hTurn hPar hMid
  have hNative := actual_canonical_oblique_collars_finite_height_and_stationary E
    ha hb hu hh hR he hsu hsl hrl hTip hStop U L hZU hZL
  have hOblique : (d8StoppedActualObliqueCriticalHeights E).Finite := by
    unfold d8StoppedActualObliqueCriticalHeights
    exact finite_iUnion fun tip => finite_iUnion fun k => (hNative tip k).2.1
  have hEx : ex.Finite := hExtra.union hOblique
  obtain ⟨n,y,hY,hRange,hBands,hEnds,hNodes,hFrame⟩ :=
    actual_stopped_native_sorted_height_atlas E M R circle hCircle hN hNK hEx S hS
  have hYfinite : (range y).Finite := finite_range _
  have hHits : ∀ j, FHit (range y) j :=
    actual_stopped_native_finite_height_pullback_by_literal_collar E M R hOut hYfinite
      (hTurn _ hYfinite) (fun tip k => (hNative tip k).2.2 _ hYfinite) hPar hMid
  refine ⟨n,y,hY,hRange,hBands,?_,hNodes,hFrame⟩
  intro j
  exact ⟨(hEnds j).1,(hEnds j).2.1,(hEnds j).2.2,hHits j⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_sorted_height_atlas_with_obliques
