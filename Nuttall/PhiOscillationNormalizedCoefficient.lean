import Nuttall.PhiOscillationSaddleNormalization

namespace Nuttall

open Complex MeasureTheory Set

/-- The normalized error in the two-saddle coefficient is bounded by
the local Gaussian error divided by π, plus the exponentially small
complement. -/
theorem phiOscillationCoefficient_normalized_error_le {k : ℕ} {a δ γ η : ℝ} {w : ℂ}
    (hk : k ≠ 0) (ha : 0 < a) (hδ : 0 ≤ δ) (hsep : δ < w.arg)
    (hinside : w.arg+δ ≤ Real.pi) (hs : (a:ℂ)*w*exp w = -1)
    (hH : ∀ θ ∈ Icc (-Real.pi) Real.pi \
        (Icc (w.arg-δ) (w.arg+δ) ∪ Icc (-(w.arg+δ)) (-(w.arg-δ))),
        -a*(exp (circleMap 0 ‖w‖ θ)).re ≤ -a*(exp w).re-γ)
    (hlocal : ‖Real.sqrt (k:ℝ) •
      (∫ v in -δ..δ, phiOscillationSaddleAmplitude (k:ℝ) (a:ℂ) w v *
        exp ((k:ℂ)*(phiOscillationAngularPhase (a:ℂ) w (v:ℂ)-
          phiOscillationAngularPhase (a:ℂ) w 0))) -
      (2*(a:ℂ)^2*exp (9*w/4))*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)‖ ≤ η) :
    let z := 1/w-log w
    let u := exp (I*((k:ℝ)*z.im:ℝ))
    let M := (2*(a:ℂ)^2*exp (9*w/4))*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)
    |Real.sqrt (k:ℝ)/((k:ℝ)^2*Real.exp ((k:ℝ)*z.re)) *
      (phiOscillationCoefficient k ((k:ℂ)*(a:ℂ))).re - (u*M).re/Real.pi| ≤
      η/Real.pi + (2*a^2*Real.exp (9*‖w‖/4)+3*a*Real.exp (5*‖w‖/4)) *
        (Real.sqrt (k:ℝ)*Real.exp (-(k:ℝ)*γ)) := by
  let z := 1/w-log w
  let G := Real.exp ((k:ℝ)*z.re)
  let s := Real.sqrt (k:ℝ)
  let d := (k:ℝ)^2*G
  let u := exp (I*((k:ℝ)*z.im:ℝ))
  let M := (2*(a:ℂ)^2*exp (9*w/4))*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)
  let J := ∫ v in -δ..δ, phiOscillationSaddleAmplitude (k:ℝ) (a:ℂ) w v *
    exp ((k:ℂ)*(phiOscillationAngularPhase (a:ℂ) w (v:ℂ)-
      phiOscillationAngularPhase (a:ℂ) w 0))
  let B := 2*a^2*Real.exp (9*‖w‖/4)+3*a*Real.exp (5*‖w‖/4)
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
  have hk0 : 0 < (k:ℝ) := by linarith
  have hG : 0 < G := Real.exp_pos _
  have hd : 0 < d := by dsimp [d]; positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨E, hE, hEb⟩ := phiOscillationCoefficient_two_saddle_decomposition
    hk ha hδ hsep hinside hs hH
  have hF : (phiOscillationCoefficient k ((k:ℂ)*(a:ℂ))).re =
      d*(u*J).re/Real.pi + E.re := by
    rw [hE, Complex.add_re, phiOscillation_exp_split]
    change _ + E.re = d*(u*J).re/Real.pi + E.re
    have hfac : (k:ℂ)^2 * ((G:ℂ)*u)*J = (d:ℂ)*(u*J) := by
      dsimp [d]
      push_cast
      ring
    rw [hfac, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  have hEb' : ‖E‖ ≤ d*B*Real.exp (-(k:ℝ)*γ) := by
    have he : (2*((k:ℝ)*a)^2*Real.exp (9*‖w‖/4)+3*((k:ℝ)*a)*Real.exp (5*‖w‖/4))
        ≤ (k:ℝ)^2*B := by
      have hmul := mul_le_mul_of_nonneg_right hk1 hk0.le
      have hp := mul_le_mul_of_nonneg_right hmul
        (show 0 ≤ 3*a*Real.exp (5*‖w‖/4) by positivity)
      dsimp [B]
      nlinarith only [hp]
    rw [mul_div_assoc, phiOscillation_relative_contour_exp k hs] at hEb
    exact hEb.trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq
      (by dsimp [d, G, z]; ring))
  have hmain : |(u*(s • J - M)).re|/Real.pi ≤ η/Real.pi := by
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    refine (Complex.abs_re_le_norm _).trans ?_
    have hu : ‖u‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    rw [norm_mul, hu, one_mul]
    exact hlocal
  have htail : |(s/d)*E.re| ≤ B*(s*Real.exp (-(k:ℝ)*γ)) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hs0 hd.le)]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm E).trans hEb')
      (div_nonneg hs0 hd.le)).trans_eq ?_
    field_simp
  change |(s/d)*(phiOscillationCoefficient k ((k:ℂ)*(a:ℂ))).re -
    (u*M).re/Real.pi| ≤ _
  rw [hF]
  have hsplit : s/d*(d*(u*J).re/Real.pi + E.re) - (u*M).re/Real.pi =
      (u*(s • J-M)).re/Real.pi + (s/d)*E.re := by
    rw [mul_sub, Complex.sub_re, Complex.real_smul,
      show u*((s:ℂ)*J) = (s:ℂ)*(u*J) by ring, Complex.re_ofReal_mul]
    field_simp [hd.ne', Real.pi_ne_zero]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ htail)
  rwa [abs_div, abs_of_pos Real.pi_pos]

#print axioms phiOscillationCoefficient_normalized_error_le

end Nuttall
