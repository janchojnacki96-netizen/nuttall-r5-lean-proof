import Nuttall.DeficitICauchyPiecewisePhysicalTrace

/-! A single normal sequence can serve any finite family of
canonical strong traces. Iterated positive subsequence refinement
preserves the old a.e. limits, and never identifies values
chosen by unrelated existential estimates. -/
namespace Nuttall.DeficitI

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Refine an already chosen approach sequence for a finite family.
No product-space convergence theorem is necessary: at each step
the existing strong-to-a.e. result refines the natural index
sequence, so all preceding limits survive on their a.e. sets. -/
theorem cauchyStrongTrace_finset_ae_refinement
    {ι β : Type*} {l : Filter β} (S : Finset ι)
    (D : ι → β → CauchyArcL2) (d : ι → β → ℝ → ℂ) (u : ι → CauchyArcL2)
    (hD : ∀ i, Tendsto (D i) l (𝓝 (u i)))
    (hd : ∀ i, ∀ᶠ x in l, (D i x : ℝ → ℂ) =ᵐ[volume] d i x)
    (a : ℕ → β) (ha : Tendsto a atTop l) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∀ᵐ s ∂(volume : Measure ℝ), ∀ i∈S,
        Tendsto (fun n => d i (a (j n)) s) atTop (𝓝 (u i s)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id,tendsto_id,Filter.Eventually.of_forall ?_⟩
    intro s i hi
    simp at hi
  | @insert i S hi ih =>
    obtain ⟨j,hj,hOld⟩ := ih
    have hjA : Tendsto (fun n => a (j n)) atTop l := ha.comp hj
    have hD' : Tendsto (fun n => D i (a (j n))) atTop (𝓝 (u i)) := (hD i).comp hjA
    have hd' : ∀ᶠ n : ℕ in atTop, (D i (a (j n)) : ℝ → ℂ) =ᵐ[volume] d i (a (j n)) :=
      hjA.eventually (hd i)
    obtain ⟨j',hj',hNew⟩ := cauchyStrongTrace_ae_approach
      (fun n => D i (a (j n))) (fun n => d i (a (j n))) (u i) hD' hd'
    refine ⟨j ∘ j',hj.comp hj',?_⟩
    filter_upwards [hOld,hNew] with s hPrevious hAdded
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hAdded
    · exact (hPrevious k hk).comp hj'

end

#print axioms Nuttall.DeficitI.cauchyStrongTrace_finset_ae_refinement

end Nuttall.DeficitI
