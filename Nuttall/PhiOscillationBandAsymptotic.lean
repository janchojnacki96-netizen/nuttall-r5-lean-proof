import Nuttall.PhiOscillationUniformCompetitors

namespace Nuttall

open Complex Filter
open scoped Topology

/-- The expansion of the selected coefficient and the uniform bound for
all the other coefficients hold for the same saddle branch. -/
theorem phiOscillation_band_asymptotic {h η : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hη : 0 < η)
    (hmargin : (1+η)*h^2 < 1-η) :
    let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
    ∃ (w : ℂ → ℂ) (τ C : ℝ),
      let H (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).re
      let Θ (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).im
      let A (x : ℝ) := phiOscillationLeadingAmplitude (a x) (w x)
      AnalyticAt ℂ w 0 ∧ w 0 = ((Real.pi/2:ℝ):ℂ)*I ∧ 0 < τ ∧ 0 < C ∧
      ContinuousAt A 0 ∧ A 0 ≠ 0 ∧
      (∀ x : ℝ, |x| ≤ τ → deriv Θ x ≤ -(1-η)/(Real.pi/2)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, |x| ≤ τ →
        |(phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))).re /
          ((k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*H x)) -
          2*(exp (I*((k:ℝ)*Θ x:ℝ))*A x).re| < ε) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (x : ℝ),
        Real.log (k:ℝ) ≤ n → (n:ℝ) ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) →
        |x| ≤ h/(n:ℝ) →
        let s := Real.log ((k:ℝ)*(1/(Real.pi/2))/(Real.pi*(n:ℝ)^2))
        |x| ≤ τ ∧
        (∑' j : ℕ, if j = n then 0 else
          ‖phiOscillationCoefficient k (phiComplexCoordinate j (((s+x)/4:ℝ):ℂ))‖) /
          ((k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*H x)) ≤ C/(k:ℝ) := by
  obtain ⟨w,ρ,m,hw,hw0,hρ,hm,hprofile,hF⟩ := phiOscillationCoefficient_local_expansion hη
  let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
  let A (x : ℝ) := phiOscillationLeadingAmplitude (a x) (w x)
  let H (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).re
  let Θ (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).im
  let b := 1/(1+(Real.pi/2)^2)
  let b₁ := (1-η)*b/2
  let b₂ := (1+η)*b/2
  have hη₁ : η < 1 := by nlinarith [mul_nonneg hη.le (sq_nonneg h)]
  have hb₁ : 0 ≤ b₁ := by unfold b₁ b; positivity
  have hb₂ : 0 ≤ b₂ := by unfold b₂ b; positivity
  have hgap : 0 < b₁-b₂*h^2 := by
    have hpos := mul_pos (sub_pos.mpr hmargin) (show 0 < b/2 by unfold b; positivity)
    dsimp [b₁,b₂]
    linarith only [show ((1-η)-(1+η)*h^2)*(b/2) = (1-η)*b/2-(1+η)*b/2*h^2 by ring,
      hpos]
  have hw' : ContinuousAt w ((0:ℝ):ℂ) := by simpa using hw.continuousAt
  have hwc := hw'.comp continuous_ofReal.continuousAt
  have hq0 : (1+w 0).re = 1 := by simp [hw0, Complex.mul_re]
  have hAc : ContinuousAt A 0 :=
    continuousAt_phiOscillationLeadingAmplitude (by unfold a; fun_prop) hwc
      (by simpa only [Complex.ofReal_zero, hq0] using zero_lt_one)
  have hA0 : A 0 ≠ 0 := by
    intro he
    have hp : m ≤ ‖A 0‖ := (hprofile 0 (by simpa using hρ.le)).2.2.2.2
    simp [he] at hp
    linarith
  let M := ‖A 0‖+1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨r,hr,hAr⟩ := Metric.eventually_nhds_iff.mp
    (hAc.norm.eventually (eventually_lt_nhds (show ‖A 0‖ < M by unfold M; linarith)))
  let τ := min ρ (r/2)
  have hτ : 0 < τ := lt_min hρ (half_pos hr)
  have hτρ : τ ≤ ρ := min_le_left _ _
  have hMbound (x : ℝ) (hx : |x| ≤ τ) : ‖A x‖ ≤ M := by
    apply (hAr _).le
    rw [Real.dist_0_eq_abs]
    exact (hx.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hlocal : ∀ᶠ k : ℕ in atTop, ∀ y : ℝ, |y| ≤ τ →
      ‖phiOscillationCoefficient k ((k:ℂ)*(a y:ℂ))‖ ≤
        (1+2*M)*(k:ℝ)^2*Real.exp ((k:ℝ)*H y) := by
    filter_upwards [hF 1 zero_lt_one,eventually_ge_atTop (1:ℕ)] with k hk hk1
    intro y hy
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
    have hk0 : 0 < (k:ℝ) := zero_lt_one.trans_le hk'
    let f := phiOscillationCoefficient k ((k:ℂ)*(a y:ℂ))
    let U := exp (I*((k:ℝ)*Θ y:ℝ))
    let scale := (k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*H y)
    have hs : 0 < scale := by unfold scale; positivity
    have herr : |f.re/scale-2*(U*A y).re| < 1 := hk y (hy.trans hτρ)
    have hU : ‖U‖ = 1 := by simp [U, Complex.norm_exp, Complex.mul_re]
    have hA : |(U*A y).re| ≤ M := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul,hU,one_mul]
      exact hMbound y hy
    have htri := abs_add_le (f.re/scale-2*(U*A y).re) (2*(U*A y).re)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_div,
      abs_of_pos hs] at htri
    have hf : |f.re| ≤ (1+2*M)*scale :=
      (div_le_iff₀ hs).mp (by linarith [herr.le])
    have hfi : f.im = 0 := by
      unfold f
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      exact phiOscillationCoefficient_im_eq_zero k _
    have hf_eq : f = (f.re:ℂ) := by apply Complex.ext <;> simp [hfi]
    change ‖f‖ ≤ _
    rw [show ‖f‖ = |f.re| by conv_lhs => rw [hf_eq]; rw [Complex.norm_real, Real.norm_eq_abs]]
    refine hf.trans ?_
    unfold scale
    have hpow : (k:ℝ)^(3/2:ℝ) ≤ (k:ℝ)^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hk' (by norm_num)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) (by positivity)
  have hquad (x : ℝ) (hx : |x| ≤ τ) : b₁*x^2 ≤ H 0-H x ∧ H 0-H x ≤ b₂*x^2 :=
    ⟨(hprofile x (hx.trans hτρ)).2.1,(hprofile x (hx.trans hτρ)).2.2.1⟩
  obtain ⟨C,hC,hcomp⟩ := phiOscillation_competitor_uniform_le_inv hτ hh hh₁ hb₁ hb₂
    (by positivity) hgap (phiOscillation_critical_height hw0) hquad hlocal
  refine ⟨w,τ,C,hw,hw0,hτ,hC,hAc,hA0,?_,?_,?_⟩
  · exact fun x hx => (hprofile x (hx.trans hτρ)).2.2.2.1
  · intro ε hε
    exact (hF ε hε).mono (fun _ hk x hx => hk x (hx.trans hτρ))
  · have hlogs := (tendsto_atTop.1 (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop))
        (max 1 (h/τ)))
    filter_upwards [hcomp,hlogs] with k hk hlog
    intro n x hn hnk hx
    have hlogn := hlog.trans hn
    have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hlogn)
    have hτn : h/τ ≤ (n:ℝ) := (le_max_right _ _).trans hlogn
    have hxn : h/(n:ℝ) ≤ τ :=
      (div_le_iff₀ hn0).mpr (by simpa only [mul_comm] using (div_le_iff₀ hτ).mp hτn)
    exact ⟨hx.trans hxn, hk n x hn hnk hx⟩

#print axioms phiOscillation_band_asymptotic

end Nuttall
