import Nuttall.MomentRadiusCounting
import Mathlib.Analysis.SpecificLimits.Basic

namespace Nuttall

open Filter Set
open scoped Topology

/-- Prefix formulation of lower density: the finite set of strict gaps
inherits any eventual lower proportion of simple line zeros *in radius
order*. Transferring a published height-order proportion to this
hypothesis is a separate zero-counting obligation. -/
theorem radius_gap_eventually_proportion
    (R γ : ℕ → ℝ) (hR : Monotone R) (S : ℕ → Finset ℕ)
    (hS : ∀ K, S K ⊆ Finset.range (K+1))
    (hline : ∀ K i, i ∈ S K → R i=γ i)
    (hγ : ∀ K, Set.InjOn γ (↑(S K) : Set ℕ))
    (c : ℝ)
    (hprop : ∀ ε : ℝ, 0<ε → ∀ᶠ K : ℕ in atTop, c-ε≤((S K).card:ℝ)/(K:ℝ))
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ K : ℕ in atTop, c-ε≤
      (((Finset.range K).filter fun n => R n<R (n+1)).card:ℝ)/(K:ℝ) := by
  have hInv : Tendsto (fun K : ℕ => 1/(K:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ K : ℕ in atTop, 1/(K:ℝ) < ε/2 :=
    hInv.eventually (gt_mem_nhds (by positivity : 0<ε/2))
  filter_upwards [hprop (ε/2) (by positivity),hsmall,
    eventually_ge_atTop (1:ℕ)] with K hp hs hK
  have H := card_simpleLine_le_card_radii (Finset.range (K+1)) (S K) (hS K)
    γ R (hline K) (hγ K)
  rw [card_distinct_radius_prefix R hR K] at H
  have H' : ((S K).card:ℝ) ≤
      1+(((Finset.range K).filter fun n => R n<R (n+1)).card:ℝ) := by exact_mod_cast H
  have hnonneg : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hdiv := div_le_div_of_nonneg_right H' hnonneg
  rw [add_div] at hdiv
  linarith only [hp,hs,hdiv]

#print axioms radius_gap_eventually_proportion

end Nuttall
