import Nuttall.PhiOscillationRealProfile
import Nuttall.PhiOscillationLeadingAmplitude

namespace Nuttall

open Complex Filter
open scoped Topology

/-- The local expansion in section 3.1, with the phase and nonvanishing
leading amplitude controlled on the same fixed real interval. -/
theorem phiOscillationCoefficient_local_expansion {η : ℝ} (hη : 0 < η) :
    let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
    ∃ (w : ℂ → ℂ) (τ m : ℝ),
      let β := 1/(1+(Real.pi/2)^2)
      let P (x : ℝ) := phiOscillationSaddleValue w (x:ℂ)
      let H (x : ℝ) := (P x).re
      let Θ (x : ℝ) := (P x).im
      let A (x : ℝ) := phiOscillationLeadingAmplitude (a x) (w x)
      AnalyticAt ℂ w 0 ∧ w 0 = ((Real.pi/2:ℝ):ℂ)*I ∧
      0 < τ ∧ 0 < m ∧
      (∀ x : ℝ, |x| ≤ τ →
        (a x:ℂ)*w x*exp (w x) = -1 ∧
        ((1-η)*β/2)*x^2 ≤ H 0-H x ∧ H 0-H x ≤ ((1+η)*β/2)*x^2 ∧
        deriv Θ x ≤ -(1-η)/(Real.pi/2) ∧ m ≤ ‖A x‖) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, |x| ≤ τ →
        |(phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))).re /
          ((k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*H x)) -
          2*(exp (I*((k:ℝ)*Θ x:ℝ))*A x).re| < ε := by
  let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
  obtain ⟨w,ρ,hρ,hw,hw0,hP₁,hP₂,hP₃,hs,hF⟩ := phiOscillationCoefficient_two_saddle_asymptotic
  obtain ⟨σ,hσ,hP⟩ :=
    phiOscillationSaddle_real_profile hw hw0 hP₁ hP₂ hP₃ hη
  let A (x : ℝ) := phiOscillationLeadingAmplitude (a x) (w x)
  have hwc : ContinuousAt (fun x : ℝ => w (x:ℂ)) 0 := by
    have hw' : ContinuousAt w ((0:ℝ):ℂ) := by simpa using hw.continuousAt
    exact hw'.comp continuous_ofReal.continuousAt
  have hq0 : (1+w 0).re = 1 := by simp [hw0, Complex.mul_re]
  have hq : ∀ᶠ x : ℝ in 𝓝 0, 0 < (1+w x).re := by
    have h : ContinuousAt (fun x : ℝ => (1+w x).re) 0 :=
      continuous_re.continuousAt.comp (continuousAt_const.add hwc)
    exact h.eventually (eventually_gt_nhds (show 0 < (1+w 0).re by rw [hq0]; norm_num))
  have hAc : ContinuousAt A 0 :=
    continuousAt_phiOscillationLeadingAmplitude (by unfold a; fun_prop) hwc
      (by simpa only [Complex.ofReal_zero, hq0] using zero_lt_one)
  have hA0 : 0 < ‖A 0‖ := norm_pos_iff.mpr (phiOscillationLeadingAmplitude_ne_zero
    (by unfold a; positivity) (by simpa only [Complex.ofReal_zero, hq0] using zero_lt_one))
  let m := ‖A 0‖/2
  have hm : 0 < m := half_pos hA0
  have hAn : ∀ᶠ x : ℝ in 𝓝 0, m < ‖A x‖ :=
    hAc.norm.eventually (eventually_gt_nhds (half_lt_self hA0))
  obtain ⟨r,hr,hdata⟩ := Metric.eventually_nhds_iff.mp (hq.and hAn)
  let τ := min ρ (min σ (r/2))
  have hτ : 0 < τ := lt_min hρ (lt_min hσ (half_pos hr))
  have hτρ : τ ≤ ρ := min_le_left _ _
  have hτσ : τ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have hτr : τ ≤ r/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnear (x : ℝ) (hx : |x| ≤ τ) : dist x 0 < r := by
    rw [Real.dist_0_eq_abs]
    exact (hx.trans hτr).trans_lt (half_lt_self hr)
  refine ⟨w,τ,m,hw,hw0,hτ,hm,?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hP x (hx.trans hτσ)
    exact ⟨hs x (hx.trans hτρ),h₁,h₂,h₃,(hdata (hnear x hx)).2.le⟩
  · intro ε hε
    filter_upwards [hF ε hε, eventually_gt_atTop (0:ℕ)] with k hk hkpos
    intro x hx
    have he := hk x (hx.trans hτρ)
    let z := 1/(w x)-log (w x)
    let U := exp (I*((k:ℝ)*z.im:ℝ))
    have hcurv := (hdata (hnear x hx)).1
    have hscale := phiOscillation_gaussian_order_scale (show 0 < (k:ℝ) by exact_mod_cast hkpos)
    have hm' : (2*(a x:ℂ)^2*exp (9*w x/4))*((2*(Real.pi:ℂ))/(1+w x))^(1/2:ℂ) =
        (2*(Real.pi:ℂ))*A x := by
      rw [phiOscillation_gaussian_factor_eq hcurv]
      unfold A phiOscillationLeadingAmplitude
      ring
    change |Real.sqrt (k:ℝ)/((k:ℝ)^2*Real.exp ((k:ℝ)*z.re)) *
        (phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))).re -
        (U*((2*(a x:ℂ)^2*exp (9*w x/4))*((2*(Real.pi:ℂ))/(1+w x))^(1/2:ℂ))).re/Real.pi| < ε at he
    rw [hm', show U*((2*(Real.pi:ℂ))*A x) = ((2*Real.pi:ℝ):ℂ)*(U*A x) by push_cast; ring,
      Complex.re_ofReal_mul] at he
    have ht : (2*Real.pi)*(U*A x).re/Real.pi = 2*(U*A x).re := by
      field_simp
    rw [ht] at he
    rw [show phiOscillationSaddleValue w (x:ℂ) = z by
      unfold phiOscillationSaddleValue z
      rw [one_div]]
    change |(phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))).re /
      ((k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*z.re)) - 2*(U*A x).re| < ε
    rw [← hscale]
    have hcoeff : (phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))).re /
        (((k:ℝ)^2/Real.sqrt (k:ℝ))*Real.exp ((k:ℝ)*z.re)) =
        Real.sqrt (k:ℝ)/((k:ℝ)^2*Real.exp ((k:ℝ)*z.re)) *
          (phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))).re := by
      have hk' : 0 < (k:ℝ) := by exact_mod_cast hkpos
      field_simp [ne_of_gt hk', ne_of_gt (Real.sqrt_pos.2 hk'), Real.exp_ne_zero]
    rwa [hcoeff]

#print axioms phiOscillationCoefficient_local_expansion

end Nuttall
