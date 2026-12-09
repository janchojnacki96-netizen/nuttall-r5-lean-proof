import Nuttall.LimitTwoFarModeWeighted
import Nuttall.LimitTwoCriticalWindow

/-!
The actual floor scales in (10.4). Polynomial growth of E and the displayed
bound on K from (7.4) are enough for the normalized exponential loss.
The coefficient envelope itself remains an explicit input.
-/

namespace Nuttall.LimitTwo

open Filter
open scoped Topology

/-- Derivative-order truncation in §10. -/
noncomputable def farModeCutoff (q : ℕ) : ℕ :=
  ⌊(criticalWindowRadius q : ℝ) / Real.sqrt (Real.log (Real.log (q : ℝ)))⌋₊

theorem eventually_far_mode_scale_constraints {δ η e k : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (he : 0 ≤ e) (hk : 0 ≤ k) :
    ∀ᶠ q : ℕ in atTop,
      let a := criticalWindowRadius q
      let B := farModeCutoff q
      0 < a ∧ (B : ℝ) ≤ a / 4 ∧
        (a : ℝ) * Real.exp (-(δ / 2)) ≤ (↑(a - B) : ℝ) ∧
        (q : ℝ) ^ e ≤ Real.exp (η * a / 2) ∧
        2 * (Real.pi / 8) * (k * (q : ℝ)^2 / Real.log (q : ℝ)) / a ≤ η * a / 2 := by
  let R : ℝ := Real.pi / 8
  let x (q : ℕ) := Real.log (q : ℝ)
  let L (q : ℕ) := Real.sqrt (Real.log (x q))
  let d := 1 - Real.exp (-(δ / 2))
  have hR : 0 < R := by unfold R; positivity
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ)))
  have hden₁ : 0 < 4 * (e + 1) := by positivity
  have hden₂ : 0 < 16 * R * (k + 1) := by positivity
  let u := min (1 / 2 : ℝ) (η / (4 * (e + 1)))
  let v := η / (16 * R * (k + 1))
  have hu : 0 < u := lt_min (by norm_num) (div_pos hη hden₁)
  have hv : 0 < v := div_pos hη hden₂
  have hqTop : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxTop : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp hqTop
  have hLTop : Tendsto L atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hxTop)
  have hsmall₁ : Tendsto (fun q : ℕ => (x q)^2 / (q : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, x] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hqTop
  have hsmall₂ : Tendsto (fun q : ℕ => Real.log (x q) / x q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hxTop
  filter_upwards [hqTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hxTop.eventually (eventually_ge_atTop (1 : ℝ)),
    hLTop.eventually (eventually_ge_atTop (max 4 (1 / d))),
    (tendsto_order.1 hsmall₁).2 u hu, (tendsto_order.1 hsmall₂).2 v hv]
      with q hq hx hL hsq hlog
  let a := criticalWindowRadius q
  let B := farModeCutoff q
  change 0 < a ∧ (B : ℝ) ≤ a / 4 ∧
    (a : ℝ) * Real.exp (-(δ / 2)) ≤ (↑(a - B) : ℝ) ∧
    (q : ℝ) ^ e ≤ Real.exp (η * a / 2) ∧
    2 * R * (k * (q : ℝ)^2 / x q) / a ≤ η * a / 2
  have hx₀ : 0 < x q := zero_lt_one.trans_le hx
  have hL₄ : 4 ≤ L q := (le_max_left _ _).trans hL
  have hLδ : 1 / d ≤ L q := (le_max_right _ _).trans hL
  have hL₀ : 0 < L q := lt_of_lt_of_le (by norm_num) hL₄
  have hll : 0 ≤ Real.log (x q) := Real.log_nonneg hx
  have hLs : (L q)^2 = Real.log (x q) := Real.sq_sqrt hll
  have hx_sq : x q ≤ (x q)^2 := by
    simpa only [one_mul, pow_two] using (mul_le_mul_of_nonneg_right hx hx₀.le)
  have hLx : L q ≤ x q := by
    apply (Real.sqrt_le_left hx₀.le).mpr
    linarith only [Real.log_le_sub_one_of_pos hx₀, hx_sq]
  have hsq₂ : (x q)^2 ≤ (1 / 2 : ℝ) * q :=
    (div_le_iff₀ hq).mp (hsq.le.trans (min_le_left _ _))
  have hqdiv₂ : 2 ≤ (q : ℝ) / L q := (le_div_iff₀ hL₀).mpr (by
    linarith only [hLx, hx_sq, hsq₂])
  have hafloor : (q : ℝ) / L q < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha₁ : (1 : ℝ) ≤ a := by linarith only [hqdiv₂, hafloor]
  have ha₀ : 0 < (a : ℝ) := zero_lt_one.trans_le ha₁
  have ha : 0 < a := by exact_mod_cast ha₀
  have hqa : (q : ℝ) ≤ 2 * a * L q := by
    apply (div_le_iff₀ hL₀).mp
    linarith only [hafloor, ha₁]
  have hBfloor : (B : ℝ) ≤ (a : ℝ) / L q := Nat.floor_le (by positivity)
  have hBquarter : (B : ℝ) ≤ (a : ℝ) / 4 :=
    hBfloor.trans ((div_le_iff₀ hL₀).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hL₄
        (show 0 ≤ (a : ℝ) / 4 by positivity)]))
  have hBd : (B : ℝ) ≤ (a : ℝ) * d :=
    hBfloor.trans ((div_le_iff₀ hL₀).mpr (by
      have hh := (div_le_iff₀ hd).mp hLδ
      nlinarith only [mul_le_mul_of_nonneg_left hh ha₀.le]))
  have hBnat : B ≤ a := by
    have hh : (B : ℝ) ≤ a := hBquarter.trans (by linarith)
    exact_mod_cast hh
  have hshift : (a : ℝ) * Real.exp (-(δ / 2)) ≤ (↑(a - B) : ℝ) := by
    rw [Nat.cast_sub hBnat]
    dsimp [d] at hBd
    nlinarith only [hBd]
  refine ⟨ha, hBquarter, hshift, ?_, ?_⟩
  · have hsmall : (x q)^2 * (4 * (e + 1)) ≤ η * q := by
      have hh := (le_div_iff₀ hden₁).mp (hsq.le.trans (min_le_right _ _))
      calc
        _ = ((x q)^2 / (q : ℝ) * (4 * (e + 1))) * q := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hh hq.le
    have hprod : e * x q * L q ≤ (e + 1) * (x q)^2 := by
      calc
        _ ≤ e * x q * x q := mul_le_mul_of_nonneg_left hLx (by positivity)
        _ ≤ _ := by nlinarith only [sq_nonneg (x q)]
    rw [Real.rpow_def_of_pos hq]
    apply Real.exp_le_exp.mpr
    change x q * e ≤ η * (a : ℝ) / 2
    apply (mul_le_mul_iff_right₀ hL₀).mp
    nlinarith only [hprod, hsmall, mul_le_mul_of_nonneg_left hqa hη.le]
  · have hlogB : Real.log (x q) * (16 * R * (k + 1)) ≤ η * x q := by
      have hh := (le_div_iff₀ hden₂).mp hlog.le
      calc
        _ = (Real.log (x q) / x q * (16 * R * (k + 1))) * x q := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hh hx₀.le
    have hlogK : 16 * R * k * Real.log (x q) ≤ η * x q := by
      calc
        _ ≤ Real.log (x q) * (16 * R * (k + 1)) := by
          nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hR.le) hll]
        _ ≤ _ := hlogB
    have hq₂ := pow_le_pow_left₀ hq.le hqa 2
    have hK' : 4 * R * k * (q : ℝ)^2 ≤ η * (a : ℝ)^2 * x q := by
      calc
        _ ≤ 4 * R * k * (2 * a * L q)^2 := mul_le_mul_of_nonneg_left hq₂ (by positivity)
        _ = (a : ℝ)^2 * (16 * R * k * Real.log (x q)) := by
          rw [mul_pow, mul_pow, hLs]
          ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hlogK (sq_nonneg (a : ℝ))]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ha₀).mpr
    apply (div_le_iff₀ hx₀).mpr
    nlinarith only [hK']

/-- The exponentially small distant contribution at the precise sampled orders
of the manuscript, conditional on its §7 coefficient envelope. The eventual
threshold is independent of t, the coefficients, and the set of kept indices. -/
theorem exists_eventually_far_theta_weighted_sum_le_exp_decay
    {t₀ t₁ δ e k : ℝ} (ht : t₀ ≤ t₁) (hδ : 0 < δ) (he : 0 ≤ e) (hk : 0 ≤ k) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ q : ℕ in atTop,
      let a := criticalWindowRadius q
      let B := farModeCutoff q
      ∀ {t E K : ℝ}, t₀ ≤ t → t ≤ t₁ → 0 ≤ E → 0 ≤ K →
      E ≤ (q : ℝ)^e → K ≤ k * (q : ℝ)^2 / Real.log (q : ℝ) →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ),
      (∀ l ∈ S, l ≤ B) →
      (∀ l ∈ S, |c l| ≤ E * K^l / (l.factorial : ℝ)) →
      (∀ l ∈ S, Summable (farThetaDerivativeAbs a (a - l) t δ)) ∧
      (let U := C * ((a : ℝ) * Real.sqrt a) * (a.factorial : ℝ) *
          (Real.pi / 8)⁻¹ ^ a * Real.exp (-η * a)
       (∑ l ∈ S, |c l| * (∑' j, farThetaDerivativeAbs a (a - l) t δ j)) ≤ U ∧
       |∑ l ∈ S, c l * (∑' j, farThetaDerivativeSigned a (a - l) t δ j)| ≤ U) := by
  obtain ⟨C, η, hC, hη, hb⟩ := exists_far_theta_weighted_sum_le_exp_decay ht hδ
  refine ⟨C, η, hC, hη, ?_⟩
  filter_upwards [eventually_far_mode_scale_constraints hδ hη he hk] with q hq
  intro a B t E K htt₀ htt₁ hE hK hEp hKp S c hS hc
  change 0 < a ∧ (B : ℝ) ≤ a / 4 ∧
    (a : ℝ) * Real.exp (-(δ / 2)) ≤ (↑(a - B) : ℝ) ∧
    (q : ℝ)^e ≤ Real.exp (η * a / 2) ∧
    2 * (Real.pi / 8) * (k * (q : ℝ)^2 / Real.log (q : ℝ)) / a ≤ η * a / 2 at hq
  obtain ⟨ha, hB, hshift, hEmax, hKmax⟩ := hq
  have hKa : 2 * (Real.pi / 8) * K / a ≤
      2 * (Real.pi / 8) * (k * (q : ℝ)^2 / Real.log (q : ℝ)) / a := by
    gcongr
  obtain ⟨hs, hsum⟩ :=
    hb ha hB hshift htt₀ htt₁ hE hK (hEp.trans hEmax) (hKa.trans hKmax) S c hS hc
  exact ⟨hs, hsum, (abs_farThetaDerivativeSigned_weighted_sum_le a t δ S c hs).trans hsum⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_far_mode_scale_constraints
#print axioms Nuttall.LimitTwo.exists_eventually_far_theta_weighted_sum_le_exp_decay
