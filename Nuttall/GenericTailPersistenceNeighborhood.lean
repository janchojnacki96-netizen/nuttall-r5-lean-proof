import Nuttall.GenericTailPersistenceLocal
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open Filter MeasureTheory Set
open scoped ContDiff Topology
open private wronskian_congr_nhds from Nuttall.GenericTailPersistenceLocal

/-- At the endpoint itself, it suffices to have a smooth neighborhood
of the closed tail rather than global smoothness. The integrability
and signs are still required only on the closed tail. -/
theorem genericTail_preserves_strict_wronskian_signs_closed_neighborhood (g : ℝ → ℝ)
    (r : ℕ) {b a : ℝ} (hb : b < a)
    (hg : ContDiffOn ℝ ((2*(r-1) : ℕ) : ℕ∞ω) g (Ioi b))
    (hIntegrable : ∀ j ≤ 2*(r-1), IntegrableOn (iteratedDeriv j g) (Ici a))
    (hlim : ∀ j < 2*(r-1), Tendsto (iteratedDeriv j g) atTop (𝓝 0))
    (hW : ∀ p, 1 ≤ p → p ≤ r → ∀ t ≥ a, 0 < kernelMinorSign p * wronskian g p t) :
    ∀ p, 1 ≤ p → p ≤ r → ∀ t ≥ a, 0 < kernelMinorSign p * wronskian (genericTail g) p t := by
  let c := (b+a)/2
  have hbc : b < c := by dsimp [c]; linarith
  have hca : c < a := by dsimp [c]; linarith
  obtain ⟨G,hG,eG⟩ := exists_global_contDiff_eqOn_right hbc hg
  have eN (x : ℝ) (hx : c < x) : G =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact eG (le_of_lt (mem_Ioi.mp hy))
  have hd (j : ℕ) : EqOn (iteratedDeriv j g) (iteratedDeriv j G) (Ici a) := by
    intro x hx
    exact ((eN x (hca.trans_le (mem_Ici.mp hx))).iteratedDeriv_eq j).symm
  have hi (j : ℕ) (hj : j ≤ 2*(r-1)) : IntegrableOn (iteratedDeriv j G) (Ici a) :=
    (hIntegrable j hj).congr_fun (hd j) measurableSet_Ici
  have hl (j : ℕ) (hj : j < 2*(r-1)) : Tendsto (iteratedDeriv j G) atTop (𝓝 0) := by
    apply (hlim j hj).congr'
    filter_upwards [eventually_ge_atTop a] with x hx
    exact hd j hx
  have hW' (q : ℕ) (hq : 1 ≤ q) (hqr : q ≤ r) (s : ℝ) (hs : a ≤ s) :
      0 < kernelMinorSign q * wronskian G q s := by
    rw [wronskian_congr_nhds (eN s (hca.trans_le hs)) q]
    exact hW q hq hqr s hs
  intro p hp hpr t ht
  have tail_eq : genericTail G =ᶠ[𝓝 t] genericTail g := by
    filter_upwards [isOpen_Ioi.mem_nhds (hca.trans_le ht)] with y hy
    apply setIntegral_congr_fun measurableSet_Ici
    intro z hz
    exact eG ((le_of_lt (mem_Ioi.mp hy)).trans (mem_Ici.mp hz))
  rw [← wronskian_congr_nhds tail_eq p]
  exact genericTail_preserves_strict_wronskian_signs G r a hG hi hl hW' p hp hpr t ht

#print axioms genericTail_preserves_strict_wronskian_signs_closed_neighborhood

end Nuttall
