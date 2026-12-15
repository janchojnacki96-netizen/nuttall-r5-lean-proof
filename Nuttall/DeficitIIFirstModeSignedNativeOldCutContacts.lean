import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI CurvedRoot LensCommonCollar
noncomputable section

/-- On the signed stopped atlas a single actual old-K contact at
each circle is enough: the exterior rays and the two whole banks
cannot contribute any other old-K contacts. No saddle-box sign
restriction is used to transfer this fact to the exact native cells. -/
theorem firstMode_native_old_cut_contacts_of_circle_singletons
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    {b : ℝ} {χ : ℝ → ℝ}
    (hTip : ∀ tip : Bool, (E tip).chart.tip.im = if tip then b else -b)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    (hCircle : ∀ tip, ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(E tip).chart.tip‖ = (E tip).ρ} = {z})
    (hBank : ∀ bank, Disjoint (d8StoppedNativeBankCarrier E M bank) (curvedCut b χ)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    ∀ i, ((A i).closedSource ∩ curvedCut b χ).Finite := by
  intro A i
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩ | ⟨bank,j⟩
  · change (((E tip).analyticSource p).closedSource ∩ curvedCut b χ).Finite
    rcases p with j | p
    · obtain ⟨z,hz⟩ := hCircle tip
      apply (Set.finite_singleton z).subset
      intro w hw
      rw [← hz]
      exact ⟨hw.2,(E tip).nativeCircle_closedSource_subset_sphere j hw.1⟩
    cases p with
    | none =>
      have hd := (E tip).nativeRay_disjoint_cut (χ:=χ) tip (hTip tip) (hOut tip)
      apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
      intro z hz
      exact (Set.disjoint_left.mp hd hz.1 hz.2).elim
    | some j =>
      have hh : ∃ bank, ((E tip).analyticSource (.inr (some j))).closedSource ⊆
          d8StoppedNativeBankCarrier E M bank := by
        cases tip <;> cases j
        · refine ⟨false,?_⟩
          rw [(E false).collar_closedSource false]
          exact fun _ h => Or.inl (Or.inl h)
        · refine ⟨true,?_⟩
          rw [(E false).collar_closedSource true]
          exact fun _ h => Or.inl (Or.inl h)
        · refine ⟨true,?_⟩
          rw [(E true).collar_closedSource false]
          exact fun _ h => Or.inl (Or.inr h)
        · refine ⟨false,?_⟩
          rw [(E true).collar_closedSource true]
          exact fun _ h => Or.inl (Or.inr h)
      obtain ⟨bank,hb⟩ := hh
      apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
      intro z hz
      exact (Set.disjoint_left.mp (hBank bank) (hb hz.1) hz.2).elim
  · change (((R bank j).cells.source k).closedSource ∩ curvedCut b χ).Finite
    apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
    intro z hz
    have hp := (R bank j).cells.source_subset_parent k hz.1
    exact (Set.disjoint_left.mp (hBank bank) (Or.inr (mem_iUnion_of_mem j hp)) hz.2).elim

end
end Nuttall.DeficitII
