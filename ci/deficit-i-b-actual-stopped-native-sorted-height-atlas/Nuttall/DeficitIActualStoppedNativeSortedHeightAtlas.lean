import Nuttall.DeficitIActualStoppedNativeUnifiedHeightEvents
import Mathlib.Data.Finset.Sort

namespace Nuttall.DeficitI
open Complex Set
noncomputable section

/-- Sort the exact finite native physical event HEIGHTS once, keeping
coincident events at one level rather than imposing a false order on
their spatial contacts. Every open adjacent band is nonempty and
misses every scheduled endpoint, stationary level and true or K
contact. Extra frame heights can be supplied in the same set. -/
theorem actual_stopped_native_sorted_height_atlas
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool→ℝ) (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    {N NK : Set ℂ} (hN : N.Finite) (hNK : NK.Finite) {extra : Set ℝ} (hExtra : extra.Finite)
    (S : D8StoppedArcIndex E M R→Set ℝ) (hS : ∀ j, (S j).Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let endpt := d8StoppedNativeHeightEndpoint E M R
    let Nodes := CauchyPhysicalNativeCells.contactNodes RR N
    let Levels := extra ∪ (Complex.im '' (Nodes∪NK)) ∪
      (range (fun j => ((A j).point 0).im) ∪ range (fun j => ((A j).point (endpt j)).im)) ∪
      (range (fun tip : Bool => ((E tip).outRay 0).im) ∪ ⋃ j, S j)
    ∃ n : ℕ, ∃ y : Fin (n+1)→ℝ, StrictMono y ∧ range y=Levels ∧
      (∀ k : Fin n,
        (y k.castSucc+y k.succ)/2 ∈ Ioo (y k.castSucc) (y k.succ) ∧
        Disjoint (Ioo (y k.castSucc) (y k.succ)) Levels) ∧
      (∀ j, ((A j).point 0).im∈range y ∧ ((A j).point (endpt j)).im∈range y ∧ S j⊆range y) ∧
      (∀ z∈Nodes∪NK, z.im∈range y) ∧ extra⊆range y := by
  intro RR A endpt Nodes Levels
  obtain ⟨hF,hEdge,hRay,hNodes,hEx⟩ :=
    actual_stopped_native_unified_height_events E M R circle hCircle hN hNK hExtra S hS
  let s := hF.toFinset
  have hs : (s : Set ℝ)=Levels := hF.coe_toFinset
  have hPos : 0<s.card := by
    apply Finset.card_pos.mpr
    refine ⟨((E true).outRay 0).im,?_⟩
    change ((E true).outRay 0).im∈(s:Set ℝ)
    rw [hs]
    exact hRay true
  let n := s.card-1
  have hn : s.card=n+1 := by
    dsimp only [n]
    omega
  let y := s.orderEmbOfFin hn
  have hRange : range y=Levels := (s.range_orderEmbOfFin hn).trans hs
  refine ⟨n,y,y.strictMono,hRange,?_,?_,?_,?_⟩
  · intro k
    have hk : k.castSucc<k.succ := by
      change k.val < k.val+1
      omega
    have hY := y.strictMono hk
    refine ⟨⟨by linarith only [hY],by linarith only [hY]⟩,?_⟩
    apply Set.disjoint_left.mpr
    intro z hz hZ
    have hYr : z∈range y := by rwa [hRange]
    obtain ⟨j,rfl⟩ := hYr
    have hL : k.castSucc<j := lt_of_not_ge (fun h => (not_lt_of_ge (y.strictMono.monotone h)) hz.1)
    have hR : j<k.succ := lt_of_not_ge (fun h => (not_lt_of_ge (y.strictMono.monotone h)) hz.2)
    change k.val<j.val at hL
    change j.val<k.val+1 at hR
    omega
  · intro j
    rw [hRange]
    exact ⟨(hEdge j).1,(hEdge j).2.1,(hEdge j).2.2.2⟩
  · intro z hz
    rw [hRange]
    exact hNodes z hz
  · rw [hRange]
    exact hEx

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_sorted_height_atlas
