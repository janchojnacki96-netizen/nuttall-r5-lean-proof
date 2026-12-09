import Nuttall.LimitTwoCriticalWindow
import Mathlib.Analysis.Complex.Exponential

/-! Explicit floor scales and the exponential deficit in (10.1). -/

namespace Nuttall.LimitTwo

open Filter
open scoped Topology

noncomputable def criticalLogScale (q : ℕ) : ℝ :=
  Real.sqrt (Real.log (Real.log (q:ℝ)))

noncomputable def criticalDerivativeAmplitude (a : ℕ) : ℝ :=
  ((a:ℝ)*Real.sqrt a)*(a.factorial:ℝ)*(Real.pi/8)⁻¹^a

theorem tendsto_criticalLogScale_atTop : Tendsto criticalLogScale atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem eventually_criticalFloor_bounds :
    ∀ᶠ q : ℕ in atTop, let L := criticalLogScale q; let a := criticalWindowRadius q
      1 ≤ Real.log q ∧ 1 ≤ L ∧ 1 ≤ a ∧ (q:ℝ) ≤ 2*(a:ℝ)*L ∧ (a:ℝ)*L ≤ q := by
  let x (q:ℕ) := Real.log (q:ℝ)
  have hTop : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp hTop
  have hs : Tendsto (fun q : ℕ => (x q)^2/(q:ℝ)) atTop (𝓝 0) := by
    simpa [x,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hTop
  filter_upwards [hx.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_criticalLogScale_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_order.1 hs).2 (1/2) (by norm_num),
    hTop.eventually (eventually_gt_atTop (0:ℝ))] with q hq hL hsmall hqp
  intro L a
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hxq : 1 ≤ x q := hq
  have hsq : x q ≤ (x q)^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hxq (zero_le_one.trans hxq)
  have hLx : L ≤ x q := by
    apply (Real.sqrt_le_left (zero_le_one.trans hxq)).mpr
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hxq),hsq]
  have hQ : 2*L ≤ (q:ℝ) := by
    have H := (div_lt_iff₀ hqp).mp hsmall
    linarith only [H,hLx,hsq]
  have hf : (q:ℝ)/L < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : (1:ℝ) ≤ a := by linarith only [(le_div_iff₀ hL₀).mpr hQ,hf]
  exact ⟨hq,hL,by exact_mod_cast ha,
    (div_le_iff₀ hL₀).mp (by linarith only [hf,ha]),
    (le_div_iff₀ hL₀).mp (Nat.floor_le (by positivity))⟩

private theorem factorial_lower_pure (a : ℕ) :
    ((a:ℝ)/Real.exp 1)^a ≤ (a.factorial:ℝ) := by
  have h := Real.pow_div_factorial_le_exp (a:ℝ) (by positivity) a
  have h' := (div_le_iff₀ (by positivity : 0 < (a.factorial:ℝ))).mp h
  rw [div_pow, ← Real.exp_nat_mul, mul_one]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h')

private theorem eventually_log_mul_le_half {C : ℝ} (hC : 0 < C) :
    ∀ᶠ y : ℝ in atTop, Real.log (C*y) ≤ y/2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (4*Real.log C),
    (tendsto_order.1 Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).2
      (1/4) (by norm_num)] with y hy hCy hlog
  rw [Real.log_mul hC.ne' hy.ne']
  have H := (div_lt_iff₀ hy).mp hlog
  linarith only [hCy,H]

/-- The integrated-part envelope is smaller than the leading derivative
amplitude by exp(−q sqrt(log log q)/8) for sufficiently large q.
The non-sharp factor 1/8 is sufficient for the later Mellin step. -/
theorem eventually_integrated_envelope_superexp {k : ℝ} (hk : 0 < k) :
    ∀ᶠ q : ℕ in atTop,
      let a := criticalWindowRadius q
      let K := k*(q:ℝ)^2/Real.log q
      64*(q:ℝ)^3*K^a/(a.factorial:ℝ) * Real.exp (2*Real.sqrt (K*Real.log q)) ≤
        criticalDerivativeAmplitude a * Real.exp (-(q:ℝ)*criticalLogScale q/8) := by
  let R : ℝ := Real.pi/8
  let C : ℝ := 4*R*k*(Real.exp 1)^2
  have hC : 0 < C := by unfold C R; positivity
  have hR : 0 < R := by unfold R; positivity
  have hqTop : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hyTop := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hqTop)
  filter_upwards [eventually_criticalFloor_bounds,
    hyTop.eventually (eventually_log_mul_le_half hC),
    hqTop.eventually (eventually_ge_atTop (max 1 (Real.log 64))),
    tendsto_criticalLogScale_atTop.eventually (eventually_ge_atTop (8*(4+2*Real.sqrt k)))]
      with q hFloor hY hq hLarge
  intro a K
  let L := criticalLogScale q
  let x := Real.log (q:ℝ)
  let u := (a:ℝ)/Real.exp 1
  obtain ⟨hx,hL,ha,hqa,_⟩ := hFloor
  have hq₁ : (1:ℝ) ≤ q := (le_max_left _ _).trans hq
  have hq₀ : (0:ℝ) < q := zero_lt_one.trans_le hq₁
  have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha₀ : (0:ℝ) < a := zero_lt_one.trans_le ha₁
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hu : 0 < u := by unfold u; positivity
  have hK : 0 ≤ K := by change 0 ≤ k*(q:ℝ)^2/x; positivity
  have hLL : L^2 = Real.log x := Real.sq_sqrt (Real.log_nonneg hx)
  have hY' : Real.log (C*L^2) ≤ L^2/2 := by
    rw [hLL]
    exact hY
  have hW : C*L^2/x ≤ Real.exp (-L^2/2) := by
    have hV : Real.log (C*L^2/x) ≤ -L^2/2 := by
      rw [Real.log_div (by positivity : C*L^2 ≠ 0) hx₀.ne', ← hLL]
      linarith only [hY']
    have hh := Real.exp_le_exp.mpr hV
    rwa [Real.exp_log (by positivity : 0 < C*L^2/x)] at hh
  have hratio : R*K/u^2 ≤ C*L^2/x := by
    have hh := pow_le_pow_left₀ hq₀.le hqa 2
    change R*(k*(q:ℝ)^2/x)/((a:ℝ)/Real.exp 1)^2 ≤ (4*R*k*(Real.exp 1)^2)*L^2/x
    apply (div_le_iff₀ (by positivity : 0 < ((a:ℝ)/Real.exp 1)^2)).mpr
    apply (mul_le_mul_iff_right₀ hx₀).mp
    calc
      _ = R*k*(q:ℝ)^2 := by field_simp
      _ ≤ R*k*(2*(a:ℝ)*L)^2 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp; ring
  have hP : 64*(q:ℝ)^3 ≤ Real.exp (4*q) := by
    have h₆ : Real.log 64 ≤ (q:ℝ) := (le_max_right _ _).trans hq
    have hh : Real.log (64*(q:ℝ)^3) ≤ 4*q := by
      rw [Real.log_mul (by norm_num : (64:ℝ) ≠ 0) (by positivity), Real.log_pow]
      change Real.log 64+3*Real.log (q:ℝ) ≤ 4*q
      linarith only [h₆,Real.log_le_sub_one_of_pos hq₀]
    have hv := Real.exp_le_exp.mpr hh
    rwa [Real.exp_log (by positivity : 0 < 64*(q:ℝ)^3)] at hv
  have hS : Real.sqrt (K*Real.log q) = Real.sqrt k*(q:ℝ) := by
    change Real.sqrt ((k*(q:ℝ)^2/x)*x) = _
    rw [div_mul_cancel₀ _ hx₀.ne', Real.sqrt_mul hk.le, Real.sqrt_sq hq₀.le]
  have hFac : u^a ≤ (a.factorial:ℝ) := factorial_lower_pure a
  have hNum : (R*K)^a ≤ ((a.factorial:ℝ)^2) * Real.exp (-(a:ℝ)*L^2/2) := by
    have hB := pow_le_pow_left₀ (show 0 ≤ R*K/u^2 by positivity) (hratio.trans hW) a
    rw [div_pow, ← Real.exp_nat_mul] at hB
    have hm := (div_le_iff₀ (by positivity : 0 < (u^2)^a)).mp hB
    calc
      _ ≤ Real.exp ((a:ℝ)*(-L^2/2))*(u^2)^a := hm
      _ = ((u^a)^2)*Real.exp (-(a:ℝ)*L^2/2) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 a, mul_comm]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hFac 2) (by positivity)
  have hExp : 4*(q:ℝ) + 2*(Real.sqrt k*(q:ℝ)) + (-(a:ℝ)*L^2/2) ≤ -(q:ℝ)*L/8 := by
    have H := mul_le_mul_of_nonneg_right hqa hL₀.le
    have J := mul_le_mul_of_nonneg_right hLarge hq₀.le
    nlinarith only [H,J]
  have hTmp : 64*(q:ℝ)^3 * (R*K)^a * Real.exp (2*Real.sqrt (K*Real.log q)) ≤
      ((a.factorial:ℝ)^2)*Real.exp (-(q:ℝ)*L/8) := by
    calc
      _ ≤ (Real.exp (4*q)*(((a.factorial:ℝ)^2)*Real.exp (-(a:ℝ)*L^2/2))) *
          Real.exp (2*Real.sqrt (K*Real.log q)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hP hNum (by positivity) (by positivity)) (by positivity)
      _ = ((a.factorial:ℝ)^2)*Real.exp (4*(q:ℝ)+2*(Real.sqrt k*(q:ℝ))+(-(a:ℝ)*L^2/2)) := by
        rw [hS, Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
  have hFinal : 64*(q:ℝ)^3*K^a/(a.factorial:ℝ)*Real.exp (2*Real.sqrt (K*Real.log q)) ≤
      (a.factorial:ℝ)*R⁻¹^a*Real.exp (-(q:ℝ)*L/8) := by
    apply (mul_le_mul_iff_right₀
      (show 0 < (a.factorial:ℝ)*R^a by positivity)).mp
    have hRa : R^a ≠ 0 := by positivity
    convert hTmp using 1
    · rw [mul_pow]
      field_simp
    · rw [inv_pow]
      field_simp
  refine hFinal.trans ?_
  have hA : 1 ≤ ((a:ℝ)*Real.sqrt a) :=
    one_le_mul_of_one_le_of_one_le ha₁ (by simpa using Real.sqrt_le_sqrt ha₁)
  unfold criticalDerivativeAmplitude
  calc
    _ ≤ ((a:ℝ)*Real.sqrt a)*((a.factorial:ℝ)*R⁻¹^a*Real.exp (-(q:ℝ)*L/8)) :=
      le_mul_of_one_le_left (by positivity) hA
    _ = _ := by unfold R L; ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_integrated_envelope_superexp
