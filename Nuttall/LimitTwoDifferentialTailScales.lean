import Nuttall.LimitTwoIntegratedScales
import Nuttall.LimitTwoFarModeScales

/-! Exact floor scales and exponential loss for (10.2). -/
namespace Nuttall.LimitTwo
open Filter
open scoped Topology

theorem eventually_differential_floor_bounds :
    ∀ᶠ q : ℕ in atTop, let L := criticalLogScale q
      let a := criticalWindowRadius q
      let B := farModeCutoff q
      1 ≤ B ∧ 2*B ≤ a ∧ (q:ℝ) ≤ 4*(B:ℝ)*L^2 ∧
        (q:ℝ)^2 ≤ 8*(a:ℝ)*(B:ℝ)*L^3 := by
  let x (q : ℕ) := Real.log (q:ℝ)
  have hqTop : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxTop : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp hqTop
  have hsmall : Tendsto (fun q : ℕ => (x q)^2/(q:ℝ)) atTop (𝓝 0) := by
    simpa [x,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hqTop
  filter_upwards [eventually_criticalFloor_bounds,
    tendsto_criticalLogScale_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    hqTop.eventually (eventually_gt_atTop (0:ℝ)),
    (tendsto_order.1 hsmall).2 (1/4) (by norm_num)]
    with q hFloor hL hq₀ hs
  intro L a B
  obtain ⟨hx,_,ha,hqa,haq⟩ := hFloor
  have hL₀ : 0 < L := by linarith only [hL]
  have hLL : L^2 = Real.log (x q) := Real.sq_sqrt (Real.log_nonneg hx)
  have hx₀ : 0 < x q := zero_lt_one.trans_le hx
  have hxSq : x q ≤ (x q)^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hx hx₀.le
  have hQ : 4*L^2 ≤ q := by
    have H := (div_lt_iff₀ hq₀).mp hs
    rw [hLL]
    linarith only [H,Real.log_le_sub_one_of_pos hx₀,hxSq]
  have haL : 2*L ≤ (a:ℝ) := by
    apply (mul_le_mul_iff_right₀ hL₀).mp
    have J : (q:ℝ) ≤ 2*(a:ℝ)*L := hqa
    nlinarith only [hQ,J]
  have hB₁ : (1:ℝ) ≤ B := by
    have H : (a:ℝ)/L < (B:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [H,(le_div_iff₀ hL₀).mpr haL]
  have hAB : (a:ℝ) ≤ 2*(B:ℝ)*L := by
    apply (div_le_iff₀ hL₀).mp
    have H : (a:ℝ)/L < (B:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [H,hB₁]
  have hB₂ : (2:ℝ)*(B:ℝ) ≤ a := by
    have H : (B:ℝ) ≤ (a:ℝ)/L := Nat.floor_le (by positivity)
    have J := (le_div_iff₀ hL₀).mp H
    nlinarith only [J,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg B)]
  have hqB : (q:ℝ) ≤ 4*(B:ℝ)*L^2 := by
    have H := mul_le_mul_of_nonneg_right hAB hL₀.le
    nlinarith only [hqa,H]
  refine ⟨by exact_mod_cast hB₁,by exact_mod_cast hB₂,hqB,?_⟩
  calc
    (q:ℝ)^2 = (q:ℝ)*(q:ℝ) := pow_two _
    _ ≤ (2*(a:ℝ)*L)*(4*(B:ℝ)*L^2) :=
      mul_le_mul hqa hqB hq₀.le (by positivity)
    _ = _ := by ring

private theorem eventual_log_quad_le_half {C : ℝ} (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, Real.log (C*y^2) ≤ y/2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (4*Real.log C),
    (tendsto_order.1 Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).2 (1/8) (by norm_num)]
    with y hy hyC hL
  have H := (div_lt_iff₀ hy).mp hL
  rw [Real.log_mul hC.ne' (by positivity),Real.log_pow]
  change Real.log C+2*Real.log y ≤ y/2
  linarith only [H,hyC]

/-- Uniform large-order suppression of the finite discarded part.
The scale of V is the true q²/log(q) scale of the coefficient envelope. -/
theorem eventually_differential_envelope_exp_decay {C k : ℝ} (hC : 0 < C) (hk : 0 < k) :
    ∀ᶠ q : ℕ in atTop,
      let a := criticalWindowRadius q
      let B := farModeCutoff q
      let V := k*(q:ℝ)^2/Real.log q
      C*(q:ℝ)^3*2^a*((2*V/(a:ℝ))^B/(B.factorial:ℝ))*Real.exp (2*Real.sqrt V) ≤
        Real.exp (-(q:ℝ)/16) := by
  let D := 16*Real.exp 1*k
  let x (q : ℕ) := Real.log (q:ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hqTop : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxTop : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp hqTop
  have hyTop := Real.tendsto_log_atTop.comp hxTop
  have hlogSmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hqTop
  filter_upwards [eventually_criticalFloor_bounds,eventually_differential_floor_bounds,
    hyTop.eventually (eventual_log_quad_le_half hD),
    hqTop.eventually (eventually_ge_atTop (max 1 (128*Real.log C))),
    (tendsto_order.1 hlogSmall).2 (1/384) (by norm_num),
    tendsto_criticalLogScale_atTop.eventually (eventually_ge_atTop (64*Real.log 2)),
    (Real.tendsto_sqrt_atTop.comp hxTop).eventually (eventually_ge_atTop (128*Real.sqrt k))]
    with q hF hG hLog hq hSmall hLbig hXbig
  intro a B V
  let L := criticalLogScale q
  obtain ⟨hx,hL,ha,_,haq⟩ := hF
  obtain ⟨hB,_,hqB,hprod⟩ := hG
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hB₀ : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hq₀ : (0:ℝ) < q := zero_lt_one.trans_le ((le_max_left ..).trans hq)
  have hx₀ : 0 < x q := zero_lt_one.trans_le hx
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLL : L^2 = Real.log (x q) := Real.sq_sqrt (Real.log_nonneg hx)
  have hV : 0 < V := by unfold V; positivity
  have hratio : (2*V/(a:ℝ))/((B:ℝ)/Real.exp 1) ≤ D*L^3/x q := by
    have HH := mul_le_mul_of_nonneg_right hprod hx₀.le
    unfold V D
    field_simp
    change 2*(q:ℝ)^2*x q ≤ x q*(a:ℝ)*(B:ℝ)*16*L^3
    nlinarith only [HH]
  have hBound : D*L^3/x q ≤ Real.exp (-L^2/2) := by
    have H : D*L^3/x q ≤ D*(L^2)^2/x q := by
      have J := pow_le_pow_right₀ hL (by norm_num : (3:ℕ)≤4)
      rw [show (L^2)^2=L^4 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left J hD.le) hx₀.le
    refine H.trans ?_
    have HH : Real.log (D*(L^2)^2/x q) ≤ -L^2/2 := by
      rw [Real.log_div (by positivity) hx₀.ne', ← hLL]
      have JJ : Real.log (D*(L^2)^2) ≤ L^2/2 := by rw [hLL]; exact hLog
      linarith only [JJ]
    have J := Real.exp_le_exp.mpr HH
    rwa [Real.exp_log (by positivity)] at J
  have hBF : ((2*V/(a:ℝ))^B/(B.factorial:ℝ)) ≤ Real.exp (-(B:ℝ)*L^2/2) := by
    let u := (B:ℝ)/Real.exp 1
    have hu : 0 < u := by unfold u; positivity
    have H := pow_le_pow_left₀ (show 0 ≤ (2*V/(a:ℝ))/u by positivity)
      (hratio.trans hBound) B
    rw [div_pow, ← Real.exp_nat_mul] at H
    calc
      _ ≤ (2*V/(a:ℝ))^B/u^B := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (factorial_lower_pure B)
      _ ≤ _ := H.trans_eq (by congr 1; ring)
  have hP : C*(q:ℝ)^3 ≤ Real.exp ((q:ℝ)/64) := by
    have H := (div_lt_iff₀ hq₀).mp hSmall
    have J : 128*Real.log C ≤ (q:ℝ) := (le_max_right ..).trans hq
    have HH : Real.log (C*(q:ℝ)^3) ≤ (q:ℝ)/64 := by
      rw [Real.log_mul hC.ne' (by positivity),Real.log_pow]
      change Real.log C+3*Real.log (q:ℝ) ≤ (q:ℝ)/64
      linarith only [H,J]
    have H' := Real.exp_le_exp.mpr HH
    rwa [Real.exp_log (by positivity)] at H'
  have h2 : (2:ℝ)^a ≤ Real.exp ((q:ℝ)/64) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left hLbig ha₀.le
    nlinarith only [H,haq]
  have hS : Real.sqrt V = (Real.sqrt k*(q:ℝ))/Real.sqrt (x q) := by
    unfold V
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul hk.le,Real.sqrt_sq hq₀.le]
  have hS' : 2*Real.sqrt V ≤ (q:ℝ)/64 := by
    rw [hS, ← mul_div_assoc]
    apply (div_le_iff₀ (Real.sqrt_pos.2 hx₀)).mpr
    change 128*Real.sqrt k ≤ Real.sqrt (x q) at hXbig
    have H := mul_le_mul_of_nonneg_right hXbig hq₀.le
    nlinarith only [H]
  calc
    _ ≤ Real.exp ((q:ℝ)/64)*Real.exp ((q:ℝ)/64)*
        Real.exp (-(B:ℝ)*L^2/2)*Real.exp ((q:ℝ)/64) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul hP h2 (by positivity) (by positivity))
        hBF (by positivity) (by positivity)) (Real.exp_le_exp.mpr hS') (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hqB,hq₀]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_differential_envelope_exp_decay
