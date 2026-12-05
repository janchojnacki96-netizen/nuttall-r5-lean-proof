import Nuttall.MomentXiUpperZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Finite.Prod

namespace Nuttall

open Complex Set

private theorem analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have hU : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp) 1
  have h₂ : (2:ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hn := riemannZeta_ne_zero_of_one_le_re (show 1 ≤ (2:ℂ).re by norm_num)
  have h₂n : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    rw [(analyticOn_riemannZeta 2 h₂).analyticOrderAt_eq_zero.mpr hn]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected analyticOn_riemannZeta hU.isPreconnected h₂
    (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hs) h₂n

/-- On the actual upper-strip zero set, the natural analytic order is
a strictly positive finite multiplicity. -/
theorem analyticOrderNatAt_riemannZeta_pos {s : ℂ} (hs : s∈riemannUpperStripZeros) :
    0 < analyticOrderNatAt riemannZeta s := by
  obtain ⟨_,_,hi,hz⟩ := hs
  have h₁ : s ≠ 1 := by
    intro H
    rw [H,Complex.one_im] at hi
    exact (lt_irrefl 0 hi)
  have ha := analyticOn_riemannZeta s (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using h₁)
  have hn := ha.analyticOrderAt_ne_zero.mpr hz
  have hc := Nat.cast_analyticOrderNatAt (analyticOrderAt_riemannZeta_ne_top h₁)
  by_contra! h
  have he : analyticOrderNatAt riemannZeta s=0 := Nat.le_zero.mp h
  rw [he,Nat.cast_zero] at hc
  exact hn hc.symm

/-- A tag counts one copy of a zeta zero up to its analytic multiplicity.
Distinct tags at the same point should not be mistaken for distinct radii. -/
noncomputable def riemannUpperStripZeroTags : Set (ℂ×ℕ) :=
  {p | p.1∈riemannUpperStripZeros ∧ p.2 < analyticOrderNatAt riemannZeta p.1}

theorem finite_riemannUpperStripZeroTags_below (V : ℝ) :
    ({p ∈ riemannUpperStripZeroTags | p.1.im ≤ V} : Set (ℂ×ℕ)).Finite := by
  let Z : Set ℂ := {s∈riemannUpperStripZeros | s.im≤V}
  let fibre (s : ℂ) : Set (ℂ×ℕ) :=
    ({s} : Set ℂ) ×ˢ {j : ℕ | j < analyticOrderNatAt riemannZeta s}
  have hz : Z.Finite := finite_riemannUpperStripZeros_below V
  have hf : (⋃ s ∈ Z, fibre s).Finite :=
    hz.biUnion fun s _ => (Set.finite_singleton s).prod (Set.finite_lt_nat _)
  apply hf.subset
  rintro ⟨s,j⟩ ⟨⟨hs,hj⟩,hheight⟩
  apply Set.mem_iUnion.mpr
  refine ⟨s,Set.mem_iUnion.mpr ⟨(show s∈Z from ⟨hs,hheight⟩),?_⟩⟩
  exact ⟨Set.mem_singleton s,hj⟩

#print axioms analyticOrderNatAt_riemannZeta_pos
#print axioms finite_riemannUpperStripZeroTags_below

end Nuttall
