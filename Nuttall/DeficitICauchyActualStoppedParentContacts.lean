import Nuttall.DeficitICauchyDirectedStoppedContour
import Nuttall.DeficitICauchyLensEndpointFiniteNodes
import Nuttall.DeficitICauchyEndpointFramePair

/-! The actual labels of the final stopped contour have a finite
contact set once each named physical family has its own checked
certificate. The collection keeps both native 27-frames, includes
their real collar labels just once, and does not add a canceled cut.
This is set bookkeeping; no full-contour operator estimate is
claimed here. -/

noncomputable section

open Complex Set

namespace Nuttall.DeficitI

theorem d8StoppedContour_finite_parentContacts
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b =
      ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
        ⋃ i, (M b i).closedSource))
    (NCont NCollar : Bool → Set ℂ) (exit : Bool → Bool → ℂ)
    (hNCont : ∀ b, (NCont b).Finite) (hNCollar : ∀ b, (NCollar b).Finite)
    (hCont : ∀ b i j, i ≠ j → (M b i).closedSource ∩ (M b j).closedSource ⊆ NCont b)
    (hCollar : ∀ b tip i, d8StoppedCollarCarrier E tip b ∩ (M b i).closedSource ⊆ NCollar b)
    (hOppLip : Disjoint (Lip true) (Lip false))
    (hOppFrame : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hCircles : ∀ tip b (k : Fin 24),
      ((E tip).analyticSource (.inl k)).closedSource ∩ Lip b ⊆ {exit tip b})
    (hRays : ∀ tip b i,
      Disjoint ((E tip).analyticSource (.inr none)).closedSource (M b i).closedSource) :
    let A := d8StoppedContourSource E M
    ∃ N : Set ℂ, N.Finite ∧
      ∀ i j, i ≠ j → (A i).closedSource ∩ (A j).closedSource ⊆ N := by
  intro A
  let NF := ⋃ tip, (E tip).endpointFrameNodes
  let NL := ⋃ b, NCont b ∪ NCollar b
  let NX : Set ℂ := ⋃ tip, ⋃ b, ({exit tip b} : Set ℂ)
  let N := (NF ∪ NL) ∪ NX
  have hNF : NF.Finite := Set.finite_iUnion (fun tip => (E tip).endpointFrameNodes_finite)
  have hNL : NL.Finite := Set.finite_iUnion (fun b => (hNCont b).union (hNCollar b))
  have hNX : NX.Finite := Set.finite_iUnion (fun tip => Set.finite_iUnion (fun b => finite_singleton _))
  have hM (b : Bool) (i : ι) : (M b i).closedSource ⊆ Lip b := by
    intro z hz
    rw [hLip b]
    exact Or.inr (mem_iUnion_of_mem i hz)
  have hF (tip b : Bool) : d8StoppedCollarCarrier E tip b ⊆ Lip b := by
    intro z hz
    rw [hLip b]
    cases tip
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hz)
  have hLipOther (b c : Bool) (hn : b ≠ c) : Disjoint (Lip b) (Lip c) := by
    cases b <;> cases c
    · exact (hn rfl).elim
    · exact hOppLip.symm
    · exact hOppLip
    · exact (hn rfl).elim
  have hFrameOther (p q : Bool) (hn : p ≠ q) :
      Disjoint (E p).closedEnvelope (E q).closedEnvelope := by
    cases p <;> cases q
    · exact (hn rfl).elim
    · exact hOppFrame.symm
    · exact hOppFrame
    · exact (hn rfl).elim
  have hFrameSub (tip : Bool) (i : CauchyLensEndpointPiece) :
      ((E tip).analyticSource i).closedSource ⊆ (E tip).closedEnvelope :=
    fun _ h => Or.inr (mem_iUnion_of_mem i h)
  have hMixed (tip b : Bool) (k : CauchyLensEndpointPiece) (i : ι) :
      ((E tip).analyticSource k).closedSource ∩ (M b i).closedSource ⊆ N := by
    intro z hz
    rcases k with k|k
    · have h := hCircles tip b k ⟨hz.1,hM b i hz.2⟩
      exact Or.inr (mem_iUnion_of_mem tip (mem_iUnion_of_mem b h))
    · cases k with
      | none => exact (Set.disjoint_left.mp (hRays tip b i) hz.1 hz.2).elim
      | some k =>
        let c := Bool.xor tip k
        have hc : Bool.xor tip c = k := by cases tip <;> cases k <;> rfl
        have hf : ((E tip).analyticSource (.inr (some k))).closedSource =
            d8StoppedCollarCarrier E tip c := by
          change ((E tip).analyticSource (.inr (some k))).closedSource =
            (E tip).chart.point (Bool.xor tip c) ''
              Icc ((E tip).collar (Bool.xor tip c)).start ((E tip).collar (Bool.xor tip c)).stop
          rw [hc]
          exact (E tip).collar_closedSource k
        have hC : z ∈ d8StoppedCollarCarrier E tip c := hf ▸ hz.1
        by_cases hb : c = b
        · have hCb : z ∈ d8StoppedCollarCarrier E tip b := hb ▸ hC
          have h := hCollar b tip i ⟨hCb,hz.2⟩
          exact Or.inl (Or.inr (mem_iUnion_of_mem b (Or.inr h)))
        · exact (Set.disjoint_left.mp (hLipOther c b hb) (hF tip c hC) (hM b i hz.2)).elim
  refine ⟨N,(hNF.union hNL).union hNX,?_⟩
  intro i j hij z hz
  rcases i with ⟨tip,k⟩|⟨b,k⟩ <;> rcases j with ⟨opp,l⟩|⟨c,l⟩
  · change z ∈ ((E tip).analyticSource k).closedSource ∩
      ((E opp).analyticSource l).closedSource at hz
    by_cases he : tip = opp
    · subst opp
      have hk : k ≠ l := fun h => hij (by cases h; rfl)
      have H := (E tip).closedSources_inter_subset_frameNodes hk hz
      exact Or.inl (Or.inl (mem_iUnion_of_mem tip H))
    · exact (Set.disjoint_left.mp (hFrameOther tip opp he)
        (hFrameSub tip k hz.1) (hFrameSub opp l hz.2)).elim
  · exact hMixed tip c k l hz
  · exact hMixed opp b l k ⟨hz.2,hz.1⟩
  · change z ∈ (M b k).closedSource ∩ (M c l).closedSource at hz
    by_cases he : b = c
    · subst c
      have hk : k ≠ l := fun h => hij (by cases h; rfl)
      have H := hCont b k l hk hz
      exact Or.inl (Or.inr (mem_iUnion_of_mem b (Or.inl H)))
    · exact (Set.disjoint_left.mp (hLipOther b c he) (hM b k hz.1) (hM c l hz.2)).elim

end Nuttall.DeficitI
