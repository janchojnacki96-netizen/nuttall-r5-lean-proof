import Nuttall.PhiOscillationBandSign
import Nuttall.PhiOscillationPhaseSamples

namespace Nuttall

open Complex Filter Set

/-- On every admissible band, the phase span yields the requested number
of ordered samples of alternating strict sign in the original t-coordinate. -/
theorem phiOscillation_band_samples {h η : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (hη : 0 < η)
    (hmargin : (1+η)*h^2 < 1-η) :
    ∀ᶠ k : ℕ in atTop, ∀ (n N : ℕ),
      Real.log (k:ℝ) ≤ n → (n:ℝ) ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) →
      ((N:ℝ)+1)*Real.pi ≤ 2*(k:ℝ)*(1-η)/(Real.pi/2)*(h/(n:ℝ)) →
      let s := Real.log ((k:ℝ)*(1/(Real.pi/2))/(Real.pi*(n:ℝ)^2))
      ∃ (m : ℤ) (t : Fin (N+1) → ℝ), StrictMono t ∧
        ∀ i, t i ∈ Icc ((s-h/(n:ℝ))/4) ((s+h/(n:ℝ))/4) ∧
          0 < (-1:ℝ)^(m-(i.val:ℤ))*iteratedDeriv k W5.Phi (t i) := by
  obtain ⟨w,τ,_,_,hτ,hder,hsign⟩ := phiOscillation_band_lattice_sign hh hh₁ hη hmargin
  let Θ (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).im
  let A₀ := phiOscillationLeadingAmplitude (1/(Real.pi/2)) (w 0)
  let d := (1-η)/(Real.pi/2)
  have hη₁ : η < 1 := by nlinarith [mul_nonneg hη.le (sq_nonneg h)]
  have hd : 0 < d := by unfold d; positivity
  have hlog := tendsto_atTop.1 (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop))
    (max 1 (h/τ))
  filter_upwards [hsign,hlog,eventually_gt_atTop (0:ℕ)] with k hk hl hk0
  intro n N hn hn' hcount
  let u := h/(n:ℝ)
  have hn₁ : 1 ≤ (n:ℝ) := (le_max_left _ _).trans (hl.trans hn)
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk0
  have hu : 0 < u := div_pos hh hn0
  have hτn : h/τ ≤ (n:ℝ) := (le_max_right _ _).trans (hl.trans hn)
  have huτ : u ≤ τ := (div_le_iff₀ hn0).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ hτ).mp hτn)
  let f (x : ℝ) := (k:ℝ)*Θ x+A₀.arg
  have hAt (x : ℝ) (hx : x ∈ Icc (-u) u) :
      HasDerivAt f ((k:ℝ)*deriv Θ x) x := by
    have hx' : |x| ≤ τ := (abs_le.mpr hx).trans huτ
    have hd' : deriv Θ x ≤ -d := by
      simpa only [Θ,d,neg_div] using hder x hx'
    have hdΘ : DifferentiableAt ℝ Θ x :=
      differentiableAt_of_deriv_ne_zero (hd'.trans_lt (neg_lt_zero.mpr hd)).ne
    exact (hdΘ.hasDerivAt.const_mul (k:ℝ)).add_const A₀.arg
  have hdiff : DifferentiableOn ℝ f (Icc (-u) u) :=
    fun x hx => (hAt x hx).differentiableAt.differentiableWithinAt
  have hbound (x : ℝ) (hx : x ∈ interior (Icc (-u) u)) :
      deriv f x ≤ -(k:ℝ)*d := by
    have hxi : x ∈ Icc (-u) u := interior_subset hx
    have hx' : |x| ≤ τ := (abs_le.mpr hxi).trans huτ
    rw [(hAt x (interior_subset hx)).deriv, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Θ,d,neg_div] using hder x hx') hk'.le
  have hmono : StrictAntiOn f (Icc (-u) u) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hdiff.continuousOn fun x hx =>
      (hbound x hx).trans_lt (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hk' hd))
  have hends : -u ≤ u := by linarith
  have hspan := (convex_Icc (-u) u).image_sub_le_mul_sub_of_deriv_le
    hdiff.continuousOn (hdiff.mono interior_subset) hbound
    (-u) (left_mem_Icc.mpr hends) u (right_mem_Icc.mpr hends) hends
  have hc : ((N:ℝ)+1)*Real.pi ≤ f (-u)-f u := by
    have he : 2*(k:ℝ)*(1-η)/(Real.pi/2)*(h/(n:ℝ)) = 2*(k:ℝ)*d*u := by
      unfold d u
      ring
    rw [he] at hcount
    nlinarith only [hcount,hspan]
  obtain ⟨m,x,hxm,hx⟩ := phiOscillation_phase_samples hends Real.pi_pos
    hdiff.continuousOn hmono hc
  let s := Real.log ((k:ℝ)*(1/(Real.pi/2))/(Real.pi*(n:ℝ)^2))
  refine ⟨m,fun i => (s+x i)/4,?_,?_⟩
  · intro i j hij
    have hh := hxm hij
    dsimp
    linarith
  · intro i
    obtain ⟨hi,he⟩ := hx i
    have hA₀ : A₀ = phiOscillationLeadingAmplitude
        ((1/(Real.pi/2))*Real.exp 0) (w (0:ℝ)) := by simp [A₀]
    have phase : (k:ℝ)*Θ (x i)+A₀.arg = ((m-(i.val:ℤ):ℤ):ℝ)*Real.pi := by
      push_cast
      exact he
    have hs := hk n (x i) (m-(i.val:ℤ)) hn hn' (abs_le.mpr hi) (by rwa [hA₀] at phase)
    refine ⟨?_,hs⟩
    change (s-u)/4 ≤ (s+x i)/4 ∧ (s+x i)/4 ≤ (s+u)/4
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

#print axioms phiOscillation_band_samples

end Nuttall
