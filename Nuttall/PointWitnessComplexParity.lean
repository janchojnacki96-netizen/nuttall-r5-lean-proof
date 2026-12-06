import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace Nuttall

open Set

/-- Analytic parity on a symmetric connected complex domain is determined
by parity on the real axis. The punctured accumulation point is exhibited
explicitly, so no neighborhood in ℂ is claimed to lie on that axis. -/
theorem analytic_even_of_real_axis {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) (h0 : (0:ℂ) ∈ U)
    (hneg : ∀ z ∈ U, -z ∈ U)
    (hreal : ∀ x : ℝ, f (-(x:ℂ)) = f (x:ℂ)) :
    ∀ z ∈ U, f (-z) = f z := by
  let g (z : ℂ) := f (-z)
  have hg : AnalyticOnNhd ℂ g U := by
    intro z hz
    exact (hf (-z) (hneg z hz)).comp analyticAt_id.neg
  have ha : (0:ℂ) ∈ closure ({z | g z = f z} \ {(0:ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨((ε/2:ℝ):ℂ), ⟨hreal _, ?_⟩, ?_⟩
    · simpa only [mem_singleton_iff,Complex.ofReal_eq_zero] using
        (ne_of_gt (by linarith only [hε] : 0 < ε/2))
    · rw [dist_comm, dist_zero_right, Complex.norm_real,Real.norm_of_nonneg (by linarith only [hε])]
      linarith only [hε]
  exact hg.eqOn_of_preconnected_of_mem_closure hf hU h0 ha

#print axioms analytic_even_of_real_axis

end Nuttall
