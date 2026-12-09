import Nuttall.KernelTailPersistence
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace Nuttall

open Filter
open scoped Topology

/-- The selected ranks in §13 of the limit-two manuscript. -/
noncomputable def limitTwoWindow (q : ℕ) : ℕ :=
  q + ⌊(q : ℝ) / Real.sqrt (Real.log (Real.log (q : ℝ)))⌋₊ + 2

/-- The ratio of selected ranks to the indexing parameter tends to one.
The floor and the shift by two are both accounted for. -/
theorem tendsto_limitTwoWindow_ratio :
    Tendsto (fun q : ℕ => (limitTwoWindow q : ℝ) / (q : ℝ)) atTop (𝓝 1) := by
  let c (q : ℕ) : ℝ := (q : ℝ)
  have hc : Tendsto c atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun q => Real.sqrt (Real.log (Real.log (c q)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hc))
  have hi := tendsto_inv_atTop_zero.comp hs
  have htwo : Tendsto (fun q => 2 / c q) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hc)
  let a (q : ℕ) : ℝ := (⌊c q / Real.sqrt (Real.log (Real.log (c q)))⌋₊ : ℕ)
  have ha : Tendsto (fun q => a q / c q) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · exact Eventually.of_forall (fun q => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg q))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
      have hq' : 0 < c q := by
        change 0 < (q : ℝ)
        exact_mod_cast hq
      have hf : a q ≤ c q / Real.sqrt (Real.log (Real.log (c q))) :=
        Nat.floor_le (div_nonneg hq'.le (Real.sqrt_nonneg _))
      exact (div_le_iff₀ hq').mpr (by simpa only [div_eq_mul_inv, mul_comm, Function.comp_apply] using hf)
  refine Tendsto.congr' (f₁ := fun q => (1 : ℝ) + a q / c q + 2 / c q) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
    have hq' : c q ≠ 0 := by
      change (q : ℝ) ≠ 0
      exact_mod_cast hq.ne'
    change _ = (limitTwoWindow q : ℝ) / c q
    simp only [limitTwoWindow, Nat.cast_add, Nat.cast_ofNat]
    change 1 + a q / c q + 2 / c q = (c q + a q + 2) / c q
    rw [add_div, add_div, div_self hq']
  · simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ha |>.add htwo

/-- Monotonicity fills the gaps between nearly diagonal sampled ranks.
No bound on successive gaps, or on derivatives of the cutoff, is needed. -/
theorem tendsto_ratio_two_of_sampled_lower {m : ℕ → ℝ} {s : ℕ → ℕ}
    (hm : Monotone m)
    (hs : Tendsto (fun q : ℕ => (s q : ℝ) / (q : ℝ)) atTop (𝓝 1))
    (hlo : ∀ᶠ q : ℕ in atTop, 2 * (q : ℝ) ≤ m (s q))
    (hhi : ∀ᶠ r : ℕ in atTop, m r ≤ 2 * (r : ℝ)) :
    Tendsto (fun r : ℕ => m r / (r : ℝ)) atTop (𝓝 2) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨a, hba, ha₁⟩ := exists_between (max_lt (by norm_num) (by linarith) :
      max (0 : ℝ) (b / 2) < 1)
    have ha : 0 < a := (le_max_left _ _).trans_lt hba
    let q (r : ℕ) := ⌊a * (r : ℝ)⌋₊
    have hq : Tendsto q atTop atTop := tendsto_nat_floor_mul_atTop a ha
    have hcap : (1 : ℝ) < 1 / a := (lt_div_iff₀ ha).mpr (by simpa using ha₁)
    have hnear := hq.eventually ((tendsto_order.1 hs).2 (1 / a) hcap)
    have hratio : Tendsto (fun r : ℕ => (q r : ℝ) / (r : ℝ)) atTop (𝓝 a) :=
      (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
    have hqa := (tendsto_order.1 hratio).1 (b / 2) ((le_max_right _ _).trans_lt hba)
    filter_upwards [hnear, hq.eventually hlo, hqa, eventually_gt_atTop (0 : ℕ),
      hq.eventually (eventually_gt_atTop (0 : ℕ))] with r hnear hlow hqa hr hq'
    have hR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hQ : 0 < (q r : ℝ) := by exact_mod_cast hq'
    have hfloor : (q r : ℝ) ≤ a * (r : ℝ) := Nat.floor_le (by positivity)
    have hbound : (s (q r) : ℝ) < (r : ℝ) := by
      have h := (div_lt_iff₀ hQ).mp hnear
      apply h.trans_le
      rw [one_div, inv_mul_eq_div]
      exact (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hfloor)
    have hindex : s (q r) ≤ r := by exact_mod_cast hbound.le
    have hmr := hlow.trans (hm hindex)
    have hbq := (lt_div_iff₀ hR).mp hqa
    exact (lt_div_iff₀ hR).mpr (by linarith only [hmr,hbq])
  · intro b hb
    filter_upwards [hhi, eventually_gt_atTop (0 : ℕ)] with r h hr
    have hR : 0 < (r : ℝ) := by exact_mod_cast hr
    exact lt_of_le_of_lt ((div_le_iff₀ hR).mpr h) hb

/-- A failure of weak RR at level `m` excludes every lower level too.
This is the logical step preceding the interpolation in §13. -/
theorem kernelIntegrationOrder_gt_of_not_reverseSignRegular
    {m r : ℕ} (h : ¬ reverseSignRegular (psi m) r) :
    (m : ℕ∞) < kernelIntegrationOrder r := by
  have H : ((m+1 : ℕ) : ℕ∞) ≤ kernelIntegrationOrder r := by
    apply le_iInf
    intro l
    have hml : m < l.val := by
      apply lt_of_not_ge
      intro hle
      exact h (reverseSignRegular.psi_of_le hle l.property)
    exact_mod_cast Nat.succ_le_of_lt hml
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) H

/-- Section 13 with its analytic input isolated. The exclusion at the
selected ranks is a hypothesis, not a result of this file. -/
theorem kernelIntegrationOrder_tendsto_two_of_exclusion
    (hexcl : ∀ᶠ q : ℕ in atTop, ¬ reverseSignRegular (psi (2*q)) (limitTwoWindow q))
    (hupper : ∀ᶠ r : ℕ in atTop, kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞)) :
    Tendsto (fun r : ℕ => ((kernelIntegrationOrder r).toNat : ℝ) / (r : ℝ)) atTop (𝓝 2) := by
  have hfin (r : ℕ) : kernelIntegrationOrder r ≠ ⊤ := by
    obtain ⟨s, hs, hu⟩ := ((eventually_ge_atTop r).and hupper).exists
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (2*s))
      ((kernelIntegrationOrder_mono hs).trans hu)
  refine tendsto_ratio_two_of_sampled_lower
    (m := fun r => ((kernelIntegrationOrder r).toNat : ℝ))
    (s := limitTwoWindow) ?_ tendsto_limitTwoWindow_ratio ?_ ?_
  · intro r s hrs
    change ((kernelIntegrationOrder r).toNat : ℝ) ≤ ((kernelIntegrationOrder s).toNat : ℝ)
    exact_mod_cast ENat.toNat_le_toNat (kernelIntegrationOrder_mono hrs) (hfin s)
  · filter_upwards [hexcl] with q h
    have H := ENat.toNat_le_toNat (kernelIntegrationOrder_gt_of_not_reverseSignRegular h).le
      (hfin (limitTwoWindow q))
    rw [ENat.toNat_natCast] at H
    exact_mod_cast H
  · filter_upwards [hupper] with r h
    have H := ENat.toNat_le_toNat h (ENat.natCast_ne_top (2*r))
    rw [ENat.toNat_natCast] at H
    exact_mod_cast H

#print axioms tendsto_limitTwoWindow_ratio
#print axioms tendsto_ratio_two_of_sampled_lower
#print axioms kernelIntegrationOrder_tendsto_two_of_exclusion

end Nuttall
