import Nuttall.ReverseSignRegularity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace Nuttall.DeficitI

open Filter
open scoped Topology

private theorem rankScale_tendsto :
    Tendsto (fun r : ℕ => (r : ℝ) / Real.log r) atTop atTop := by
  have h : Tendsto (fun r : ℕ => Real.log r / (r : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with r hr
    have hR : (1 : ℝ) < r := by exact_mod_cast hr
    exact div_pos (Real.log_pos hR) (by positivity)
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h

/-- Pull back the Wronskian window to the requested rank. -/
noncomputable def inverseRank (a : ℝ) (r : ℕ) : ℕ :=
  r - ⌊a * (r : ℝ) / Real.log r⌋₊

private theorem floor_ratio {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun r : ℕ => (⌊a * (r : ℝ) / Real.log r⌋₊ : ℝ) / ((r : ℝ) / Real.log r))
      atTop (𝓝 a) := by
  simpa only [Function.comp_def, mul_div_assoc] using
    (tendsto_nat_floor_mul_div_atTop ha).comp rankScale_tendsto

private theorem floor_fraction {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun r : ℕ => (⌊a * (r : ℝ) / Real.log r⌋₊ : ℝ) / (r : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℕ => Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((floor_ratio ha).div_atTop hlog).congr' ?_
  filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with r hr
  field_simp [hr.ne']

private theorem eventually_floor_le_rank {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ r : ℕ in atTop, ⌊a * (r : ℝ) / Real.log r⌋₊ ≤ r := by
  filter_upwards [(tendsto_order.1 (floor_fraction ha)).2 1 zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with r h hr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have H := (div_lt_iff₀ hr').mp h
  rw [one_mul] at H
  exact_mod_cast H.le

theorem tendsto_inverseRank_div {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun r : ℕ => (inverseRank a r : ℝ) / r) atTop (𝓝 1) := by
  have H := (tendsto_const_nhds (x := (1 : ℝ))).sub (floor_fraction ha)
  rw [sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_floor_le_rank ha, eventually_gt_atTop (0 : ℕ)] with r h hr
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [inverseRank, Nat.cast_sub h, sub_div, div_self hr']

theorem tendsto_log_inverseRank_div {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun r : ℕ => Real.log (inverseRank a r) / Real.log r) atTop (𝓝 1) := by
  have hR : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hQ := hR.num zero_lt_one (tendsto_inverseRank_div ha)
  have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_inverseRank_div ha)).div_atTop (Real.tendsto_log_atTop.comp hR)
  have H := (tendsto_const_nhds (x := (1 : ℝ))).add h
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 1), hQ.eventually (eventually_gt_atTop 0)]
    with r hr hq
  dsimp
  rw [Real.log_div hq.ne' (zero_lt_one.trans hr).ne']
  field_simp [(Real.log_pos hr).ne']
  ring

/-- The two strict margins absorb the floor loss in the deficit and the shift of the sign
window from rank `r` to integration parameter `inverseRank a r`. -/
theorem eventually_deficit_lower_of_sign_window {c a k : ℝ}
    (hc : 0 < c) (hca : c / 2 < a) (hak : a < k) (_hk : k < 1)
    (hsign : ∀ᶠ q : ℕ in atTop,
      signRegularWronskians (2*q) (q + ⌊k * (q : ℝ) / Real.log q⌋₊)) :
    ∀ᶠ r : ℕ in atTop, c * (r : ℝ) / Real.log r ≤
      2 * (r : ℝ) - ((kernelIntegrationOrder r).toNat : ℝ) := by
  have ha : 0 < a := (half_pos hc).trans hca
  let q := inverseRank a
  have hR : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hqRatio := tendsto_inverseRank_div ha.le
  have hQ : Tendsto q atTop atTop := tendsto_natCast_atTop_iff.mp (hR.num zero_lt_one hqRatio)
  have hmove : Tendsto (fun r : ℕ => k * (((q r : ℝ) / r) /
      (Real.log (q r) / Real.log r))) atTop (𝓝 k) := by
    simpa only [Pi.div_apply, div_one, mul_one, q] using (tendsto_const_nhds (x := k)).mul
      (hqRatio.div (tendsto_log_inverseRank_div ha.le) one_ne_zero)
  filter_upwards [hQ.eventually hsign, eventually_floor_le_rank ha.le,
    (tendsto_order.1 (floor_ratio ha.le)).1 (c/2) hca,
    (tendsto_order.1 hmove).1 a hak, hR.eventually (eventually_gt_atTop 1),
    hQ.eventually (eventually_gt_atTop (1 : ℕ))] with r hs hfloor hgain hwindow hr hq
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr
  have hq1 : (1 : ℝ) < q r := by exact_mod_cast hq
  have hL := Real.log_pos hr
  have hLq := Real.log_pos hq1
  let n := ⌊a * (r : ℝ) / Real.log r⌋₊
  have hsum : q r + n = r := Nat.sub_add_cancel hfloor
  have hn : (n : ℝ) ≤ a * r / Real.log r :=
    Nat.floor_le (div_nonneg (mul_nonneg ha.le hr0.le) hL.le)
  have hcap : a * r / Real.log r ≤ k * q r / Real.log (q r) := by
    apply le_of_lt
    apply (div_lt_div_iff₀ hL hLq).mpr
    field_simp [hr0.ne', hL.ne', hLq.ne'] at hwindow
    linarith only [hwindow]
  have hrank : r ≤ q r + ⌊k * (q r : ℝ) / Real.log (q r)⌋₊ := by
    have hn' := Nat.le_floor (hn.trans hcap)
    omega
  have hrr := hs.strictReverseSignRegular.reverseSignRegular.mono hrank
  have hm := kernelIntegrationOrder_le_of_reverseSignRegular hrr
  have hfinite : kernelIntegrationOrder r ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hm
  rw [← ENat.natCast_toNat hfinite] at hm
  have hmN : (kernelIntegrationOrder r).toNat ≤ 2 * q r := by exact_mod_cast hm
  have hmR : ((kernelIntegrationOrder r).toNat : ℝ) ≤ 2 * q r := by exact_mod_cast hmN
  have hsumR : (q r : ℝ) + n = r := by exact_mod_cast hsum
  have hgain' : c / 2 * ((r : ℝ) / Real.log r) < n :=
    (lt_div_iff₀ (div_pos hr0 hL)).mp hgain
  rw [mul_div_assoc]
  linarith

/-- The conditional §1 reduction for every `0 < c < 2`. -/
theorem eventually_kernelIntegrationOrder_deficit_lower_of_subcritical
    (hsign : ∀ k : ℝ, 0 < k → k < 1 → ∀ᶠ q : ℕ in atTop,
      signRegularWronskians (2*q) (q + ⌊k * (q : ℝ) / Real.log q⌋₊))
    (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∀ᶠ r : ℕ in atTop, c * (r : ℝ) / Real.log r ≤
      2 * (r : ℝ) - ((kernelIntegrationOrder r).toNat : ℝ) := by
  obtain ⟨k, hck, hk⟩ := exists_between (show c/2 < 1 by linarith)
  obtain ⟨a, hca, hak⟩ := exists_between hck
  exact eventually_deficit_lower_of_sign_window hc hca hak hk (hsign k ((half_pos hc).trans hck) hk)

end Nuttall.DeficitI
