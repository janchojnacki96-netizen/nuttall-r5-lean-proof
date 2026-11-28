import Nuttall.PhiOscillationGaussianComparison

namespace Nuttall

open Complex MeasureTheory Set

/-- The original angular cutoff corresponds to a growing Gaussian interval. -/
theorem phiOscillation_rescaled_cutoff {k : ℝ} (hk : 0 < k) :
    k^(1/10:ℝ) / Real.sqrt k = k^(-2/5:ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hk]
  norm_num

/-- Estimate the normalized inner saddle integral against the full Gaussian
times the leading amplitude. The amplitude may depend on the order and
on the saddle parameters. -/
theorem phiOscillationSaddle_inner_integral_le {a w m : ℂ} {A W c k B ε : ℝ}
    {amp : ℝ → ℂ} (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) (hk : 0 < k)
    (hc : 0 < c) (hq : c ≤ (1+w).re) (hs : a*w*exp w = -1)
    (hwidth : k^(-2/5:ℝ) ≤ 1/2)
    (hsmall : (2*(A*Real.exp (W*Real.exp 1)+1))*k^(-1/5:ℝ) ≤ 1)
    (hamp : Continuous amp) (hB : ‖m‖ ≤ B) (hε : 0 ≤ ε)
    (hamp' : ∀ v : ℝ, |v| ≤ k^(-2/5:ℝ) → ‖amp v-m‖ ≤ ε) :
    let t := k^(-2/5:ℝ)
    let T := k^(1/10:ℝ)
    let η := (2*(A*Real.exp (W*Real.exp 1)+1))*k^(-1/5:ℝ)
    ‖Real.sqrt k • (∫ v in -t..t, amp v*exp ((k:ℂ)*
        (phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))) -
      m*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)‖ ≤
      (ε+(B+ε)*(2*η))*Real.sqrt (Real.pi/(c/2)) +
        B*(∫ x in (Icc (-T) T)ᶜ, Real.exp (-(c/2)*x^2)) := by
  let t := k^(-2/5:ℝ)
  let T := k^(1/10:ℝ)
  let η := (2*(A*Real.exp (W*Real.exp 1)+1))*k^(-1/5:ℝ)
  let s := Real.sqrt k
  let p (v : ℝ) := (k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ) -
    phiOscillationAngularPhase a w 0)
  let g (x : ℝ) := -((1+w)/2)*(x:ℂ)^2
  let e (x : ℝ) := p (x/s) - g x
  change ‖s • (∫ v in -t..t, amp v*exp (p v)) -
    m*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)‖ ≤
    (ε+(B+ε)*(2*η))*Real.sqrt (Real.pi/(c/2)) +
      B*(∫ x in (Icc (-T) T)ᶜ, Real.exp (-(c/2)*x^2))
  have hs0 : 0 < s := Real.sqrt_pos.2 hk
  have hT : 0 ≤ T := Real.rpow_nonneg hk.le _
  have hTs : T/s = t := phiOscillation_rescaled_cutoff hk
  have hη : η ∈ Icc (0:ℝ) 1 := by
    refine ⟨?_, hsmall⟩
    have hA := (norm_nonneg a).trans ha
    dsimp [η]
    positivity
  have hx (x : ℝ) (hx : x ∈ Icc (-T) T) : |x/s| ≤ t := by
    rw [abs_div, abs_of_pos hs0, ← hTs]
    exact div_le_div_of_nonneg_right (abs_le.mpr hx) hs0.le
  have he (x : ℝ) (hx' : x ∈ Icc (-T) T) : ‖e x‖ ≤ η := by
    have hsq : (s:ℂ)^2 = (k:ℂ) := by exact_mod_cast Real.sq_sqrt hk.le
    have hsc : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have hxpow : (k:ℂ)*((x/s:ℝ):ℂ)^2 = (x:ℂ)^2 := by
      rw [Complex.ofReal_div, ← hsq]
      field_simp
    have heq : e x = (k:ℂ)*(phiOscillationAngularPhase a w ((x/s:ℝ):ℂ) -
        (phiOscillationAngularPhase a w 0-(1+w)*((x/s:ℝ):ℂ)^2/2)) := by
      dsimp [e, p, g]
      linear_combination (-(1+w)/2)*hxpow
    rw [heq]
    exact phiOscillationSaddle_scaled_phase_error ha hw hk ((hx x hx').trans hwidth) (hx x hx') hs
  have hchange :
      s • (∫ v in -t..t, amp v*exp (p v)) =
        ∫ x in Icc (-T) T, amp (x/s)*exp (g x+e x) := by
    have hge (x : ℝ) : g x + e x = p (x/s) := by dsimp only [e]; abel
    simp only [hge]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_div (f := fun v => amp v*exp (p v)) hs0.ne',
      neg_div, hTs]
  have hcmp := phiOscillation_gaussian_compare (q := 1+w) (m := m)
    (amp := fun x => amp (x/s)) (err := e) hc hq (by fun_prop)
    (by dsimp [e, p, g, phiOscillationAngularPhase]; fun_prop)
    hB hε hη (fun x hx' => hamp' _ (hx x hx')) he
  have htail := phiOscillation_gaussian_truncation_le (T := T) hc hq
  rw [hchange]
  calc
    _ ≤ ‖(∫ x in Icc (-T) T, amp (x/s)*exp (g x+e x)) -
        m*(∫ x in Icc (-T) T, exp (g x))‖ +
      ‖m*((∫ x in Icc (-T) T, exp (g x))-((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ))‖ := by
        rw [mul_sub]
        let P := ∫ x in Icc (-T) T, amp (x/s)*exp (g x+e x)
        let Q := m*(∫ x in Icc (-T) T, exp (g x))
        let R := m*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)
        change ‖P-R‖ ≤ ‖P-Q‖ + ‖Q-R‖
        calc
          ‖P-R‖ = ‖(P-Q)+(Q-R)‖ := by rw [sub_add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      apply add_le_add hcmp
      rw [norm_mul]
      exact mul_le_mul hB htail (norm_nonneg _) ((norm_nonneg _).trans hB)

#print axioms phiOscillation_rescaled_cutoff
#print axioms phiOscillationSaddle_inner_integral_le

end Nuttall
