import Nuttall.PhiOscillationTwoSaddleAsymptotic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Nuttall

open Set Filter Complex
open scoped Topology Interval

/-- A nondegenerate stationary maximum gives two-sided quadratic loss on
a fixed neighborhood. -/
private theorem exists_quadratic_loss_of_deriv_deriv_neg {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (h₁ : deriv f 0 = 0)
    (h₂ : deriv (deriv f) 0 < 0) {η : ℝ} (hη : 0 < η) :
    let β := -deriv (deriv f) 0
    ∃ τ : ℝ, 0 < τ ∧ ∀ x : ℝ, |x| ≤ τ →
      ((1-η)*β/2)*x^2 ≤ f 0-f x ∧ f 0-f x ≤ ((1+η)*β/2)*x^2 := by
  let β := -deriv (deriv f) 0
  have hβ : 0 < β := neg_pos.mpr h₂
  have hcont : ContinuousAt (deriv (deriv f)) 0 :=
    ((hf.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
      (by norm_num)).continuousAt
  have hlo : ∀ᶠ y in 𝓝 (0:ℝ), -((1+η)*β) < deriv (deriv f) y :=
    hcont.eventually (eventually_gt_nhds (show -((1+η)*β) < deriv (deriv f) 0 by
      have hh : deriv (deriv f) 0 = -β := (neg_neg _).symm
      rw [hh]
      nlinarith only [mul_pos hη hβ]))
  have hhi : ∀ᶠ y in 𝓝 (0:ℝ), deriv (deriv f) y < -((1-η)*β) :=
    hcont.eventually (eventually_lt_nhds (show deriv (deriv f) 0 < -((1-η)*β) by
      have hh : deriv (deriv f) 0 = -β := (neg_neg _).symm
      rw [hh]
      nlinarith only [mul_pos hη hβ]))
  obtain ⟨u, hu, hb⟩ := Metric.eventually_nhds_iff.mp ((hf.eventually (by norm_num)).and (hlo.and hhi))
  refine ⟨u/2, half_pos hu, ?_⟩
  intro x hx
  by_cases hzero : x = 0
  · simp [hzero]
  have hregion' : uIcc 0 x ⊆ Icc (-(u/2)) (u/2) := by
    change Icc (min 0 x) (max 0 x) ⊆ _
    exact Icc_subset_Icc (le_min (by linarith) (abs_le.mp hx).1)
      (max_le (by linarith) (abs_le.mp hx).2)
  have hr (y : ℝ) (hy : y ∈ uIcc 0 x) : dist y 0 < u := by
    rw [Real.dist_0_eq_abs]
    exact (abs_le.mpr (hregion' hy)).trans_lt (half_lt_self hu)
  have hd : ContDiffOn ℝ (1+1:ℕ) f (uIcc 0 x) := fun y hy =>
    (hb (hr y hy)).1.contDiffWithinAt
  obtain ⟨y, hy, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (Ne.symm hzero) hd
  have hdiff : UniqueDiffWithinAt ℝ (uIcc 0 x) 0 := uniqueDiffOn_uIcc (Ne.symm hzero) _ left_mem_uIcc
  have hf0 : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hfirst : derivWithin f (uIcc 0 x) 0 = 0 := by rw [hf0.derivWithin hdiff, h₁]
  have hpoly : taylorWithinEval f 1 (uIcc 0 x) 0 x = f 0 := by
    rw [show (1:ℕ) = 0+1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one, hfirst]
  rw [hpoly] at ht
  have ht' : f x-f 0 = deriv (deriv f) y*x^2/2 := by
    simpa [iteratedDeriv_succ, Nat.factorial] using ht
  have hyu := hr y ((show y ∈ uIcc 0 x from ⟨hy.1.le, hy.2.le⟩))
  have hlow := mul_le_mul_of_nonneg_right (hb hyu).2.1.le (sq_nonneg x)
  have hhigh := mul_le_mul_of_nonneg_right (hb hyu).2.2.le (sq_nonneg x)
  constructor <;> nlinarith only [ht', hlow, hhigh]

/-- The real saddle height drops quadratically, and the angular phase
decreases at a uniform positive rate in the same real neighborhood. -/
theorem phiOscillationSaddle_real_profile {w : ℂ → ℂ}
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = ((Real.pi/2:ℝ):ℂ)*I)
    (hPRe : (deriv (phiOscillationSaddleValue w) 0).re = 0)
    (hPIm : (deriv (phiOscillationSaddleValue w) 0).im = -1/(Real.pi/2))
    (hPRe₂ : (deriv (deriv (phiOscillationSaddleValue w)) 0).re = -1/(1+(Real.pi/2)^2))
    {η : ℝ} (hη : 0 < η) :
    let H (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).re
    let Θ (x : ℝ) := (phiOscillationSaddleValue w (x:ℂ)).im
    let β := 1/(1+(Real.pi/2)^2)
    ∃ τ : ℝ, 0 < τ ∧
      ∀ x : ℝ, |x| ≤ τ →
        ((1-η)*β/2)*x^2 ≤ H 0-H x ∧ H 0-H x ≤ ((1+η)*β/2)*x^2 ∧
        deriv Θ x ≤ -(1-η)/(Real.pi/2) := by
  let P := phiOscillationSaddleValue w
  let H (x : ℝ) := (P (x:ℂ)).re
  let Θ (x : ℝ) := (P (x:ℂ)).im
  have hmem : w 0 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    rw [hw0]
    simp [Complex.mul_im, Real.pi_ne_zero]
  have hP : AnalyticAt ℂ P 0 := (hw.inv (slitPlane_ne_zero hmem)).sub (hw.clog hmem)
  have hHa : AnalyticAt ℝ H 0 := hP.re_ofReal
  have hΘa : AnalyticAt ℝ Θ 0 := hP.im_ofReal
  have hHeq : deriv H =ᶠ[𝓝 0] fun x : ℝ => (deriv P (x:ℂ)).re := by
    have hh := (continuous_ofReal.continuousAt (x := (0:ℝ))).eventually
      (show ∀ᶠ z : ℂ in 𝓝 ((0:ℝ):ℂ), AnalyticAt ℂ P z by
        simpa only [Complex.ofReal_zero] using hP.eventually_analyticAt)
    filter_upwards [hh] with x hx
    exact hx.differentiableAt.hasDerivAt.real_of_complex.deriv
  have hH₁ : deriv H 0 = 0 := by simpa [P] using hHeq.eq_of_nhds.trans hPRe
  have hH₂ : deriv (deriv H) 0 = -1/(1+(Real.pi/2)^2) := by
    rw [hHeq.deriv_eq]
    have hderiv := hP.deriv.differentiableAt.hasDerivAt
    have hh : HasDerivAt (fun x : ℝ => (deriv P (x:ℂ)).re)
        (deriv (deriv P) 0).re 0 := by simpa using hderiv.real_of_complex (z := 0)
    rw [hh.deriv, hPRe₂]
  have hΘ₁ : deriv Θ 0 = -1/(Real.pi/2) := by
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (x := (0:ℝ))
      (show HasDerivAt (fun x : ℝ => P (x:ℂ)) (deriv P 0) 0 by
        simpa using hP.differentiableAt.hasDerivAt.comp_ofReal (z := 0))
    exact h.deriv.trans hPIm
  obtain ⟨τ,hτ,hH⟩ := exists_quadratic_loss_of_deriv_deriv_neg hHa.contDiffAt hH₁
    (hH₂.trans_lt (div_neg_of_neg_of_pos (by norm_num) (by positivity))) hη
  let d := (1-η)/(Real.pi/2)
  have hR : 0 < Real.pi/2 := by positivity
  have hΘcont : ContinuousAt (deriv Θ) 0 := hΘa.deriv.continuousAt
  have he : ∀ᶠ y in 𝓝 (0:ℝ), deriv Θ y < -d :=
    hΘcont.eventually (eventually_lt_nhds (by
      rw [hΘ₁, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_right (by linarith) hR))
  obtain ⟨u,hu,hgap⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min τ (u/2), lt_min hτ (half_pos hu),fun x hx => ?_⟩
  have hr : dist x 0 < u := by
    rw [Real.dist_0_eq_abs]
    exact (hx.trans (min_le_right _ _)).trans_lt (half_lt_self hu)
  have hquad := hH x (hx.trans (min_le_left _ _))
  rw [hH₂, neg_div, neg_neg] at hquad
  exact ⟨hquad.1, hquad.2, (by simpa only [d, neg_div] using (hgap hr).le)⟩

#print axioms phiOscillationSaddle_real_profile

end Nuttall
