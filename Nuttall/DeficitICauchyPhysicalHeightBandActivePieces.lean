import Mathlib.Data.Finset.Filter
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic

namespace Nuttall.DeficitI
open Complex Set
noncomputable section

/-- Exactly the same active physical pieces occur at every height
of a band avoiding the genuine endpoint levels. They are active
in their STRICT chart interiors; no tangent endpoint derivative is
ever used by the graph-strip integral. -/
theorem physical_height_band_constant_active_pieces
    {ι : Type*} [Fintype ι] (low high : ι→ℝ) {Events : Set ℝ}
    (hl : ∀ i, low i∈Events) (hh : ∀ i, high i∈Events)
    {a b ya : ℝ} (ha : ya∈Ioo a b) (hGap : Disjoint (Ioo a b) Events) :
    ∃ A : Finset ι, ∀ y∈Ioo a b, ∀ i,
      (i∈A ↔ y∈Icc (low i) (high i)) ∧
      (i∈A → y∈Ioo (low i) (high i)) := by
  classical
  let A := Finset.univ.filter (fun i => ya∈Icc (low i) (high i))
  have hFull (i : ι) {s : ℝ} (hs : s∈Ioo a b) (hm : s∈Icc (low i) (high i)) :
      Ioo a b ⊆ Ioo (low i) (high i) := by
    have h1 : low i≤a := by
      by_contra! H
      exact (Set.disjoint_left.mp hGap ⟨H,hm.1.trans_lt hs.2⟩) (hl i)
    have h2 : b≤high i := by
      by_contra! H
      exact (Set.disjoint_left.mp hGap ⟨hs.1.trans_le hm.2,H⟩) (hh i)
    exact Ioo_subset_Ioo h1 h2
  refine ⟨A,?_⟩
  intro y hy i
  have hA : i∈A ↔ ya∈Icc (low i) (high i) := by simp [A]
  refine ⟨⟨fun h => Ioo_subset_Icc_self (hFull i ha (hA.mp h) hy),?_⟩,?_⟩
  · intro h
    exact hA.mpr (Ioo_subset_Icc_self (hFull i hy h ha))
  · exact fun h => hFull i ha (hA.mp h) hy

/-- Exact strict-band fiber of the physical union after genuine
monotone pieces have been chosen. Horizontal pieces and isolated nodes
can be kept in the union but only at finite event heights. -/
theorem physical_height_band_union_fiber
    {ι : Type*} [Fintype ι] (low high : ι→ℝ) (x : ι→ℝ→ℝ)
    {E : Set ℝ} {H Carrier : Set ℂ}
    (hLow : ∀ i, low i∈E) (hHigh : ∀ i, high i∈E)
    (hH : ∀ z∈H, z.im∈E)
    (hCarrier : Carrier = H ∪ ⋃ i, {z : ℂ | z.im∈Icc (low i) (high i) ∧ z.re=x i z.im})
    {a b ya : ℝ} (ha : ya∈Ioo a b) (hBand : Disjoint (Ioo a b) E) :
    ∃ A : Finset ι, ∀ z : ℂ, z.im∈Ioo a b →
      (z∈Carrier ↔ ∃ i∈A, z.re=x i z.im) ∧
      (∀ i∈A, z.im∈Ioo (low i) (high i)) := by
  obtain ⟨A,hA⟩ := physical_height_band_constant_active_pieces low high hLow hHigh ha hBand
  refine ⟨A,?_⟩
  intro z hz
  refine ⟨?_,fun i hi => (hA z.im hz i).2 hi⟩
  rw [hCarrier]
  constructor
  · rintro (h|h)
    · exact ((Set.disjoint_left.mp hBand hz) (hH z h)).elim
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,(hA z.im hz i).1.mpr hi.1,hi.2⟩
  · rintro ⟨i,hi,he⟩
    exact Or.inr (mem_iUnion_of_mem i ⟨(hA z.im hz i).1.mp hi,he⟩)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_height_band_constant_active_pieces
#print axioms Nuttall.DeficitI.physical_height_band_union_fiber
