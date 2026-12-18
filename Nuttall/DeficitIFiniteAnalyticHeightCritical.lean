import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Compact

namespace Nuttall.DeficitI
open Set Filter
open scoped Topology

/-- Finite set of horizontal-tangent levels on a closed analytic
piece. The connected analytic extension is required at both
endpoints. One known nonzero derivative may be at a true join. -/
theorem finite_height_critical_on_compact_analytic_piece
    {K U : Set ℝ} {g : ℝ→ℝ} {t₀ : ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsPreconnected U)
    (hg : AnalyticOnNhd ℝ g U) (ht₀ : t₀ ∈ U) (hn : g t₀≠0) :
    (K ∩ g ⁻¹' {0}).Finite := by
  have hEv : ∀ᶠ t in codiscreteWithin U, g t ≠ 0 := by
    rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected hU with hz | hz
    · exact False.elim (hn (hz ht₀))
    · exact hz
  have hMem : (g ⁻¹' ({0} : Set ℝ))ᶜ ∈ codiscreteWithin U := by
    change ∀ᶠ t in codiscreteWithin U, t ∉ g ⁻¹' ({0} : Set ℝ)
    simpa only [Set.mem_preimage,Set.mem_singleton_iff] using hEv
  have hD : IsDiscrete (g ⁻¹' ({0} : Set ℝ) ∩ U) :=
    isDiscrete_of_codiscreteWithin hMem
  have hSub : K ∩ g ⁻¹' ({0} : Set ℝ) ⊆ g ⁻¹' ({0} : Set ℝ) ∩ U :=
    fun _ h => ⟨h.2,hKU h.1⟩
  have hClosed : IsClosed (K ∩ g ⁻¹' ({0} : Set ℝ)) :=
    (hg.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hDZ : IsDiscrete (K ∩ g ⁻¹' ({0} : Set ℝ)) := by
    rw [isDiscrete_iff_nhdsNE] at hD ⊢
    intro t ht
    exact le_antisymm ((inf_le_inf_left _ (Filter.principal_mono.mpr hSub)).trans
      (le_of_eq (hD t (hSub ht)))) bot_le
  exact (hK.of_isClosed_subset hClosed inter_subset_left).finite hDZ

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.finite_height_critical_on_compact_analytic_piece
