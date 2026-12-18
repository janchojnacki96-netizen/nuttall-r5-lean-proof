import Nuttall.DeficitICauchyDirectedStoppedContour
import Mathlib.Data.Set.Finite.Lattice

/-! Refinement of a physical source into its genuine a.e. native
arclength cells. Counts may depend on the bank and parent. The
dependent sum does not repeat a cell or add a padded dummy source.
The actual physical carrier and both signed normal directions are
kept, after lifting proved parent-contact nodes to the refined index. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI

structure CauchyPhysicalNativeCells (A : CauchyAnalyticSource) where
  count : ℕ
  source : Fin count → CauchyAnalyticSource
  carrier : (⋃ k, (source k).closedSource) = A.closedSource
  injective : ∀ k, InjOn (source k).point (source k).support
  ownNormalMiss : ∀ k s, s ∈ (source k).support → ∀ h : ℝ, h ≠ 0 →
    (source k).point s+(h:ℂ)*I*(source k).tangent s ∉ (source k).closedSource
  finiteContacts : ∀ k l, k ≠ l → ((source k).closedSource ∩ (source l).closedSource).Finite

namespace CauchyPhysicalNativeCells

variable {A : CauchyAnalyticSource}

theorem source_subset_parent (R : CauchyPhysicalNativeCells A) (k : Fin R.count) :
    (R.source k).closedSource ⊆ A.closedSource := by
  intro z hz
  rw [← R.carrier]
  exact mem_iUnion_of_mem k hz

variable {ι : Type*} {P : ι → CauchyAnalyticSource}

abbrev Index (R : ∀ p, CauchyPhysicalNativeCells (P p)) :=
  Sigma fun p => Fin (R p).count

def physicalSource (R : ∀ p, CauchyPhysicalNativeCells (P p)) (i : Index R) :
    CauchyAnalyticSource := (R i.1).source i.2

theorem physicalSources_carrier (R : ∀ p, CauchyPhysicalNativeCells (P p)) :
    (⋃ i, (physicalSource R i).closedSource) = ⋃ p, (P p).closedSource := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨p,k⟩,hk⟩ := mem_iUnion.mp hz
    exact mem_iUnion_of_mem p ((R p).source_subset_parent k hk)
  · intro hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    rw [← (R p).carrier] at hp
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    exact mem_iUnion_of_mem ⟨p,k⟩ hk

private def localContact (R : CauchyPhysicalNativeCells A) (i j : Fin R.count) : Set ℂ :=
  if i = j then ∅ else (R.source i).closedSource ∩ (R.source j).closedSource

/-- Every old parent node, and only finitely many extra within-parent
cell contacts. No count comparison between the banks is needed. -/
def contactNodes (R : ∀ p, CauchyPhysicalNativeCells (P p)) (N : Set ℂ) : Set ℂ :=
  N ∪ ⋃ p, ⋃ i, ⋃ j, localContact (R p) i j

theorem contactNodes_finite [Finite ι] (R : ∀ p, CauchyPhysicalNativeCells (P p))
    {N : Set ℂ} (hN : N.Finite) : (contactNodes R N).Finite := by
  apply hN.union
  refine Set.finite_iUnion (fun p => Set.finite_iUnion (fun i => Set.finite_iUnion (fun j => ?_)))
  by_cases h : i = j
  · simpa only [localContact,if_pos h] using (Set.finite_empty : (∅ : Set ℂ).Finite)
  · simpa only [localContact,if_neg h] using (R p).finiteContacts i j h

theorem physicalSources_inter_subset_nodes
    (R : ∀ p, CauchyPhysicalNativeCells (P p)) {N : Set ℂ}
    (hP : ∀ p q, p ≠ q → (P p).closedSource ∩ (P q).closedSource ⊆ N)
    {i j : Index R} (hij : i ≠ j) :
    (physicalSource R i).closedSource ∩ (physicalSource R j).closedSource ⊆ contactNodes R N := by
  rcases i with ⟨p,i⟩
  rcases j with ⟨q,j⟩
  intro z hz
  change z ∈ ((R p).source i).closedSource ∩ ((R q).source j).closedSource at hz
  by_cases hpq : p = q
  · subst q
    have hin : i ≠ j := fun e => hij (by cases e; rfl)
    have hz' : z ∈ localContact (R p) i j := by
      rwa [localContact,if_neg hin]
    exact Or.inr (mem_iUnion_of_mem p (mem_iUnion_of_mem i (mem_iUnion_of_mem j hz')))
  · exact Or.inl (hP p q hpq
      ⟨(R p).source_subset_parent i hz.1,(R q).source_subset_parent j hz.2⟩)

/-- Refined actual normal traces use the same physical carrier and
inherit each parent's sign on every child. The hypotheses demand
parent contacts only; all within-parent cell contacts are supplied
by the true subdivision. -/
theorem physicalSources_directed_eventuallyOffContour [Fintype ι]
    (R : ∀ p, CauchyPhysicalNativeCells (P p)) (ε : ι → ℝ)
    (hε : ∀ p, ε p = 1 ∨ ε p = -1) {N : Set ℂ} (hN : N.Finite)
    (hP : ∀ p q, p ≠ q → (P p).closedSource ∩ (P q).closedSource ⊆ N)
    (i : Index R) :
    let A := physicalSource R
    let carrier := ⋃ p, (P p).closedSource
    ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∈ carrier \ contactNodes R N ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        (A i).point s+((((ε i.1*τ)*h : ℝ) : ℂ)*I)*(A i).tangent s ∉ carrier := by
  classical
  intro A carrier
  have hCarrier : (⋃ j, (A j).closedSource) = carrier := physicalSources_carrier R
  have hi := (A i).ae_closedSource_diff_finite_nodes (contactNodes_finite R hN)
    ((R i.1).injective i.2)
  have hOff (j : Index R) (hji : j ≠ i) :
      ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource := by
    filter_upwards [hi] with s hs
    exact fun hj => hs.2 (physicalSources_inter_subset_nodes R hP (Ne.symm hji) ⟨hs.1,hj⟩)
  have hDiag :
      ∀ᵐ s ∂volume.restrict (A i).support, ∀ h : ℝ, h ≠ 0 →
        (A i).point s+(h:ℂ)*I*(A i).tangent s ∉ (A i).closedSource :=
    (ae_restrict_mem (A i).support_measurable).mono (fun s hs => (R i.1).ownNormalMiss i.2 s hs)
  have hεi : ε i.1 ≠ 0 := by
    rcases hε i.1 with h|h <;> rw [h] <;> norm_num
  let sign : Index R → ℝ := fun j => ε j.1
  have hPos := cauchyFiniteSources_normal_eventuallyOffContour A sign 1 i hεi
    (by norm_num) hDiag hOff
  have hNeg := cauchyFiniteSources_normal_eventuallyOffContour A sign (-1) i hεi
    (by norm_num) hDiag hOff
  rw [hCarrier] at hPos hNeg
  filter_upwards [hi,hPos,hNeg] with s hs hPos hNeg
  refine ⟨⟨?_,hs.2⟩,?_⟩
  · rw [← hCarrier]
    exact mem_iUnion_of_mem i hs.1
  · intro τ hτ
    rcases hτ with rfl|rfl
    · exact hPos
    · exact hNeg

end CauchyPhysicalNativeCells
end Nuttall.DeficitI
