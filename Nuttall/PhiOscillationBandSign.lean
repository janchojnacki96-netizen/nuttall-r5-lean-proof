import Nuttall.PhiOscillationBandAsymptotic
import Nuttall.PhiOscillationSeries

namespace Nuttall

open Complex Filter
open scoped Topology

/-- A real coefficient with a strict normalized margin determines the
sign of the full derivative if the competing sum fits inside that margin. -/
theorem phiOscillation_band_sign_of_margin {k n : ℕ} {a₀ x scale ε σ : ℝ}
    (hk : 0 < k) (hn : 0 < n) (ha₀ : 0 < a₀) (hs : 0 < scale)
    (hσ : σ = 1 ∨ σ = -1) :
    let s := Real.log ((k:ℝ)*a₀/(Real.pi*(n:ℝ)^2))
    let t := (s+x)/4
    let f (j : ℕ) := phiOscillationCoefficient k (phiComplexCoordinate j (t:ℂ))
    (∑' j : ℕ, if j = n then 0 else ‖f j‖)/scale ≤ ε →
    ε < σ*(f n).re/scale →
    0 < σ*iteratedDeriv k W5.Phi t := by
  intro s t f herr hmargin
  let S : Set ℕ := {j | j ∉ ({n}:Finset ℕ)}
  let g (j : ℕ) := if j = n then 0 else ‖f j‖
  have hreal (j : ℕ) : (f j).im = 0 := by
    dsimp [f,t,s]
    rw [phiComplexCoordinate_at_band (j := j) (x := x) hk hn ha₀,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact phiOscillationCoefficient_im_eq_zero k _
  have hnorm (j : ℕ) : ‖f j‖ = ‖(f j).re‖ := by
    have he : f j = ((f j).re:ℂ) := by apply Complex.ext <;> simp [hreal]
    calc
      _ = ‖((f j).re:ℂ)‖ := congrArg norm he
      _ = _ := Complex.norm_real _
  have heq : (∑' j : S, ‖(f j.val).re‖) = ∑' j : ℕ, g j := by
    rw [tsum_subtype S (fun j : ℕ => ‖(f j).re‖)]
    apply tsum_congr
    intro j
    by_cases h : j = n <;> simp [S,g,h,hnorm]
  have hsmall : (∑' j : S, ‖(f j.val).re‖) < |(f n).re| := by
    rw [heq]
    have h := (div_lt_div_iff_of_pos_right hs).mp (herr.trans_lt hmargin)
    refine h.trans_le ?_
    rcases hσ with rfl | rfl
    · simpa using le_abs_self (f n).re
    · simpa using neg_le_abs (f n).re
  have hd := phiOscillation_dominant_term_sign k n t hsmall
  change 0 < (f n).re * iteratedDeriv k W5.Phi t at hd
  have hg (j : ℕ) : 0 ≤ g j := by unfold g; split <;> positivity
  have hε : 0 ≤ ε := (div_nonneg (tsum_nonneg hg) hs.le).trans herr
  have hp : 0 < σ*(f n).re := by
    exact (div_pos_iff_of_pos_right hs).mp (hε.trans_lt hmargin)
  rcases hσ with rfl | rfl
  · rw [one_mul] at hp ⊢
    exact pos_of_mul_pos_right hd hp.le
  · rw [neg_one_mul] at hp ⊢
    exact neg_pos.mpr (neg_of_mul_pos_right hd (by linarith))

/-- On the phase lattice the full derivative has the sign of the
corresponding parity. The phase uses the fixed argument of A(0). -/
theorem phiOscillation_band_lattice_sign {h η : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hη : 0 < η)
    (hmargin : (1+η)*h^2 < 1-η) :
    let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
    ∃ (w : ℂ → ℂ) (τ : ℝ),
      let Θ (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).im
      let A (x : ℝ) := phiOscillationLeadingAmplitude (a x) (w x)
      AnalyticAt ℂ w 0 ∧ w 0 = ((Real.pi/2:ℝ):ℂ)*I ∧ 0 < τ ∧
      (∀ x : ℝ, |x| ≤ τ → deriv Θ x ≤ -(1-η)/(Real.pi/2)) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (x : ℝ) (m : ℤ),
        Real.log (k:ℝ) ≤ n → (n:ℝ) ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) →
        |x| ≤ h/(n:ℝ) → (k:ℝ)*Θ x+(A 0).arg = (m:ℝ)*Real.pi →
        let s := Real.log ((k:ℝ)*(1/(Real.pi/2))/(Real.pi*(n:ℝ)^2))
        0 < (-1:ℝ)^m*iteratedDeriv k W5.Phi ((s+x)/4) := by
  obtain ⟨w,τ,C,hw,hw0,hτ,hC,hAc,hA0,hΘ,hF,hcomp⟩ :=
    phiOscillation_band_asymptotic hh hh₁ hη hmargin
  let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
  let Θ (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).im
  let A (x : ℝ) := phiOscillationLeadingAmplitude (a x) (w x)
  let b := ‖A 0‖
  have hb : 0 < b := norm_pos_iff.mpr hA0
  have hclose : ∀ᶠ x : ℝ in 𝓝 0, ‖A x-A 0‖ < b/4 := by
    have h : ContinuousAt (fun x : ℝ => ‖A x-A 0‖) 0 :=
      (hAc.sub (continuousAt_const (y := A 0))).norm
    exact h.eventually (eventually_lt_nhds
      (show ‖A 0-A 0‖ < b/4 by simpa using (show 0 < b/4 by positivity)))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hclose
  have hlog := tendsto_atTop.1 (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop))
    (max 1 (2*h/r))
  have hklarge := (tendsto_atTop.1
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop) (C/b+1))
  refine ⟨w,τ,hw,hw0,hτ,hΘ,?_⟩
  filter_upwards [hcomp,hF (b/2) (half_pos hb),hlog,hklarge,eventually_gt_atTop (0:ℕ)]
    with k hcompK hFK hlogK hkl hk
  intro n x m hn hnk hx hphase
  obtain ⟨hxτ,hcb⟩ := hcompK n x hn hnk hx
  have hn₁ : 1 ≤ (n:ℝ) := (le_max_left _ _).trans (hlogK.trans hn)
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hxr : dist x 0 < r := by
    have ht := (div_le_iff₀ hr).mp ((le_max_right _ _).trans (hlogK.trans hn))
    have hxn : h/(n:ℝ) ≤ r/2 := (div_le_iff₀ hn').mpr (by nlinarith only [ht])
    rw [Real.dist_0_eq_abs]
    exact (hx.trans hxn).trans_lt (half_lt_self hr)
  have hAx : ‖A x-A 0‖ < b/4 := hr' hxr
  let U := exp (I*((k:ℝ)*Θ x:ℝ))
  let σ : ℝ := (-1:ℝ)^m
  have hσ : σ = 1 ∨ σ = -1 := by
    unfold σ
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  have hU : ‖U‖ = 1 := by simp [U, Complex.norm_exp, Complex.mul_re]
  have hconst : U*A 0 = ((σ*b:ℝ):ℂ) := by
    have hp := norm_mul_exp_arg_mul_I (A 0)
    rw [← hp]
    have he : U*exp ((A 0).arg*I) = exp ((m:ℂ)*((Real.pi:ℂ)*I)) := by
      unfold U
      rw [← exp_add]
      congr 1
      change (k:ℝ)*Θ x+(A 0).arg = (m:ℝ)*Real.pi at hphase
      have hp' := congrArg (fun y : ℝ => (y:ℂ)*I) hphase
      push_cast at hp' ⊢
      linear_combination hp' 
    rw [show U*((‖A 0‖:ℂ)*exp ((A 0).arg*I)) =
      (‖A 0‖:ℂ)*(U*exp ((A 0).arg*I)) by ring, he, exp_int_mul, exp_pi_mul_I]
    unfold σ b
    push_cast
    ring
  have hre : |(U*A x).re-σ*b| < b/4 := by
    rw [← show (U*A 0).re = σ*b by rw [hconst, Complex.ofReal_re],
      ← Complex.sub_re, ← mul_sub]
    exact (abs_re_le_norm _).trans_lt (by rw [norm_mul,hU,one_mul]; exact hAx)
  let Hx := (phiOscillationSaddleValue w (x:ℂ)).re
  let scale := (k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*Hx)
  have hs : 0 < scale := by unfold scale; positivity
  let f := phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))
  have herr : |f.re/scale-2*(U*A x).re| < b/2 := hFK x hxτ
  have hsign : b < σ*f.re/scale := by
    rcases hσ with h | h
    · rw [h,one_mul]
      rw [h,one_mul] at hre
      linarith only [(abs_lt.mp herr).1,(abs_lt.mp hre).1]
    · rw [h,neg_one_mul,neg_div]
      rw [h,neg_one_mul] at hre
      linarith only [(abs_lt.mp herr).2,(abs_lt.mp hre).2]
  have hkb : C/(k:ℝ) < b := by
    apply (div_lt_iff₀ hk').mpr
    have hdiv : C/b < (k:ℝ) := by linarith only [hkl]
    simpa only [mul_comm] using (div_lt_iff₀ hb).mp hdiv
  have hbnd := phiOscillation_band_sign_of_margin hk hn0
    (show 0 < 1/(Real.pi/2) by positivity) hs hσ hcb
  apply hbnd
  have hcoord := phiComplexCoordinate_at_band (j := n) (x := x) hk hn0
    (show 0 < 1/(Real.pi/2) by positivity)
  rw [div_self hn'.ne',one_pow,mul_one] at hcoord
  change C/(k:ℝ) < σ*(phiOscillationCoefficient k _).re/scale
  rw [hcoord]
  exact hkb.trans hsign

#print axioms phiOscillation_band_sign_of_margin
#print axioms phiOscillation_band_lattice_sign

end Nuttall
