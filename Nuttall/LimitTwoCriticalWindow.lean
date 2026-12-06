import Nuttall.LimitTwoCriticalZeros
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The distinct-zero bound at the sampled critical orders. -/
namespace Nuttall.LimitTwo

open Filter

noncomputable def criticalWindowRadius (q : ℕ) : ℕ :=
  ⌊(q : ℝ) / Real.sqrt (Real.log (Real.log (q : ℝ)))⌋₊

theorem eventually_criticalWindowRadius_le :
    ∀ᶠ q : ℕ in atTop, criticalWindowRadius q ≤ q := by
  have hc : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun q : ℕ => Real.sqrt (Real.log (Real.log (q : ℝ)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hc))
  filter_upwards [hs.eventually (eventually_ge_atTop (1 : ℝ))] with q hq
  have hpos : 0 < Real.sqrt (Real.log (Real.log (q : ℝ))) := lt_of_lt_of_le zero_lt_one hq
  have hdiv : (q : ℝ) / Real.sqrt (Real.log (Real.log (q : ℝ))) ≤ (q : ℝ) :=
    (div_le_iff₀ hpos).mpr (le_mul_of_one_le_right (Nat.cast_nonneg q) hq)
  exact_mod_cast (Nat.floor_le (div_nonneg (Nat.cast_nonneg q) hpos.le)).trans hdiv

theorem eventually_criticalWindow_not_ordered_zeros :
    ∀ᶠ q : ℕ in atTop,
      reverseSignRegular (psi (2*q)) (q + criticalWindowRadius q + 2) →
      ∀ u : Fin (criticalWindowRadius q + 1) → ℝ, StrictMono u → (∀ i, 0 < u i) →
      ¬ ∀ i, criticalFamily (2*q) q (criticalWindowRadius q) (u i) = 0 := by
  filter_upwards [eventually_criticalWindowRadius_le] with q hq hRR u hu hu₀
  exact criticalFamily_not_n_succ_ordered_zeros hRR (by omega) (by omega) u hu hu₀

#print axioms eventually_criticalWindow_not_ordered_zeros

end Nuttall.LimitTwo
