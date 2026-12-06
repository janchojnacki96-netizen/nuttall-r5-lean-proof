import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! The analytic identity-principle step in the strict pivot argument of §2. -/

namespace Nuttall.LimitTwo

open Set
open scoped Topology

/-- On an open real interval, an analytic function that is nonzero somewhere
cannot vanish on a nonempty open subset. -/
theorem exists_nonzero_on_open_subset {I V : Set ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hI : IsPreconnected I)
    (hV : IsOpen V) (hVI : V ⊆ I) (hne : V.Nonempty)
    (hnz : ∃ t ∈ I, f t ≠ 0) :
    ∃ t ∈ V, f t ≠ 0 := by
  by_contra! h
  obtain ⟨v, hv⟩ := hne
  obtain ⟨t, ht, ht0⟩ := hnz
  have he : f =ᶠ[𝓝 v] 0 := Filter.Eventually.mono (hV.mem_nhds hv) fun u hu => h u hu
  exact ht0 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hI (hVI hv) he ht)

/-- A symmetric nonnegative analytic pivot kernel cannot have zero central
value unless its central slice vanishes identically. The signed inequality
is exactly the weak reverse sign of the minor with rows x,0 and columns 0,y. -/
theorem strictPivot_of_cross_minor {e : ℝ} (he : 0 < e) (G : ℝ → ℝ → ℝ)
    (han : AnalyticOnNhd ℝ (fun x => G x 0) (Ioo (-e) e))
    (hsym : ∀ t ∈ Ioo (-e) e, G 0 t = G t 0)
    (hnonneg : ∀ t ∈ Ioo (-e) e, 0 ≤ G t 0)
    (hnz : ∃ t ∈ Ioo (-e) e, G t 0 ≠ 0)
    (hminor : ∀ x ∈ Ioo (-e) 0, ∀ y ∈ Ioo 0 e,
      G x 0 * G 0 y ≤ G x y * G 0 0) :
    0 < G 0 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-e) e := ⟨neg_lt_zero.mpr he, he⟩
  by_contra! hn
  have hz : G 0 0 = 0 := le_antisymm hn (hnonneg 0 h0)
  obtain ⟨x, hx, hx0⟩ := exists_nonzero_on_open_subset han isPreconnected_Ioo
    (V := Ioo (-e) 0) isOpen_Ioo
    (fun _ hx => ⟨hx.1, hx.2.trans he⟩) (nonempty_Ioo.mpr h0.1) hnz
  obtain ⟨y, hy, hy0⟩ := exists_nonzero_on_open_subset han isPreconnected_Ioo
    (V := Ioo 0 e) isOpen_Ioo
    (fun _ hy => ⟨h0.1.trans hy.1, hy.2⟩) (nonempty_Ioo.mpr he) hnz
  have hyI : y ∈ Ioo (-e) e := ⟨h0.1.trans hy.1, hy.2⟩
  have hp := mul_pos
    (lt_of_le_of_ne (hnonneg x ⟨hx.1, hx.2.trans he⟩) hx0.symm)
    (lt_of_le_of_ne (hnonneg y hyI) hy0.symm)
  have hc := hminor x hx y hy
  rw [hsym y hyI, hz, mul_zero] at hc
  exact (not_lt_of_ge hc) hp

#print axioms exists_nonzero_on_open_subset
#print axioms strictPivot_of_cross_minor

end Nuttall.LimitTwo
