import Nuttall.PhiOscillationRate
import Mathlib.Order.LiminfLimsup

namespace Nuttall

open Filter

private theorem ratio_bounds_of_eventual_estimates {m : ℕ → ℝ} {C : ℝ}
    (hlo : ∀ᶠ r : ℕ in atTop, (r:ℝ)-C*(r:ℝ)/Real.log (r:ℝ) ≤ m r)
    (hhi : ∀ᶠ r : ℕ in atTop, m r ≤ 2*(r:ℝ)) :
    let u (r : ℕ) := m r/(r:ℝ)
    1 ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧ limsup u atTop ≤ 2 := by
  let u (r : ℕ) := m r/(r:ℝ)
  have hcast : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have huhi : ∀ᶠ r : ℕ in atTop, u r ≤ 2 := by
    filter_upwards [hhi,eventually_gt_atTop (0:ℕ)] with r h hr
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    exact (div_le_iff₀ hr').mpr h
  have hulo (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop, 1-ε ≤ u r := by
    have hlog := tendsto_atTop.1 (Real.tendsto_log_atTop.comp hcast) (max 1 (C/ε))
    filter_upwards [hlo,hlog,eventually_gt_atTop (0:ℕ)] with r hr hl hr₀
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr₀
    have hl' : 0 < Real.log (r:ℝ) :=
      zero_lt_one.trans_le ((le_max_left _ _).trans hl)
    have hlog' : C/ε ≤ Real.log (r:ℝ) := (le_max_right _ _).trans hl
    have hε' : C/Real.log (r:ℝ) ≤ ε :=
      (div_le_iff₀ hl').mpr (by
        simpa only [mul_comm] using (div_le_iff₀ hε).mp hlog')
    have hb := mul_le_mul_of_nonneg_right hε' hr'.le
    change 1-ε ≤ m r/(r:ℝ)
    apply (le_div_iff₀ hr').mpr
    rw [div_mul_eq_mul_div] at hb
    nlinarith only [hb,hr]
  have hU := isBoundedUnder_of_eventually_le huhi
  have hL := isBoundedUnder_of_eventually_ge (hulo 1 zero_lt_one)
  refine ⟨?_,liminf_le_limsup hU hL,limsup_le_of_le hL.isCoboundedUnder_le huhi⟩
  by_contra! hlt
  let ε := (1-liminf u atTop)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  have he := le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop huhi) (hulo ε hε)
  change 1-ε ≤ liminf u atTop at he
  unfold ε at he
  linarith only [he,hlt]

/-- Corollary 6.1. The ratio of the minimal integration order to the
rank has lower and upper limiting bounds 1 and 2. -/
theorem kernelIntegrationOrder_ratio_bounds :
    let u (r : ℕ) := ((kernelIntegrationOrder r).toNat:ℝ)/(r:ℝ)
    1 ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧ limsup u atTop ≤ 2 := by
  have hUpper : ∀ᶠ r : ℕ in atTop, ((kernelIntegrationOrder r).toNat:ℝ) ≤ 2*(r:ℝ) := by
    filter_upwards [eventually_kernelIntegrationOrder_le_two_mul] with r hr
    have h := ENat.toNat_le_toNat hr (ENat.natCast_ne_top (2*r))
    rw [ENat.toNat_natCast] at h
    exact_mod_cast h
  exact ratio_bounds_of_eventual_estimates
    (eventually_kernelIntegrationOrder_lower 1 zero_lt_one) hUpper

#print axioms kernelIntegrationOrder_ratio_bounds

end Nuttall
