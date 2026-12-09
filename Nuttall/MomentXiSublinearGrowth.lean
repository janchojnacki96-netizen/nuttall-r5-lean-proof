import Nuttall.MomentXiPhiCoshSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Sqrt

namespace Nuttall

open MeasureTheory Set

private theorem xi_superexp_ge_cube {t : ℝ} (ht : 0 ≤ t) :
    t^3 + t ≤ Real.exp (4*t) := by
  have H := Real.sum_le_exp_of_nonneg (show 0 ≤ 4*t by positivity) 4
  norm_num [Finset.sum_range_succ] at H
  have hc : 0 ≤ t^3 := by positivity
  nlinarith only [H,ht,hc,sq_nonneg t]

private theorem xi_linear_le_sqrt_cube {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    a*t ≤ a*Real.sqrt a + t^3 := by
  by_cases h : t ≤ Real.sqrt a
  · have H := mul_le_mul_of_nonneg_left h ha
    have hc : 0 ≤ t^3 := by positivity
    linarith only [H,hc]
  · have H := pow_le_pow_left₀ (Real.sqrt_nonneg a) (le_of_not_ge h) 2
    rw [Real.sq_sqrt ha] at H
    have H' := mul_le_mul_of_nonneg_right H ht
    have hs : 0 ≤ a*Real.sqrt a := by positivity
    nlinarith only [H',hs]

/-- The transform grows no faster than a stretched exponential of order
(3/2) in the centered variable. In the squared variable this permits an
order bound strictly below one, as needed for a genus-zero product. -/
theorem momentXiPhi_cosh_le_stretched_exp (w : ℝ) :
    8 * (∫ t in Ioi (0 : ℝ), momentXiCosh (2*w) t * W5.Phi t) ≤
      256 * Real.exp ((2*|w|+1)*Real.sqrt (2*|w|+1)) := by
  let a := 2*|w|+1
  let C := 32*Real.exp (a*Real.sqrt a)
  let f := fun t => momentXiCosh (2*w) t * W5.Phi t
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : Continuous f := by
    dsimp [f, momentXiCosh]
    exact ((Real.continuous_cosh.comp (by fun_prop))).mul W5.Phi_differentiable.continuous
  have hf (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
    exact mul_nonneg (Real.cosh_pos _).le (W5.Phi_pos t ht).le
  have hb (t : ℝ) (ht : 0 ≤ t) : f t ≤ C*Real.exp (-t) := by
    have hφ : W5.Phi t ≤ 32*Real.exp (t-Real.exp (4*t)) := by
      refine (phi_le_witness_doubleExp ht).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hp := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
        (Real.exp_nonneg (4*t))
      linarith only [hp]
    have hcosh : momentXiCosh (2*w) t ≤ Real.exp ((2*|w|)*t) := by
      have h₁ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self w) (by norm_num : (0:ℝ)≤2)) ht)
      have h₂ : Real.exp (-(2*w*t)) ≤ Real.exp (2 * |w| * t) := by
        apply Real.exp_le_exp.mpr
        have H := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (neg_le_abs w) (by norm_num : (0:ℝ)≤2)) ht
        linarith only [H]
      unfold momentXiCosh
      rw [Real.cosh_eq]
      linarith only [h₁,h₂]
    calc
      f t ≤ Real.exp (2 * |w| * t) * (32*Real.exp (t - Real.exp (4*t))) :=
        mul_le_mul hcosh hφ (W5.Phi_pos t ht).le (Real.exp_nonneg _)
      _ = 32*Real.exp (a*t - Real.exp (4*t)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        dsimp [a]
        ring
      _ ≤ C*Real.exp (-t) := by
        dsimp [C]
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        linarith only [xi_superexp_ge_cube ht, xi_linear_le_sqrt_cube ha ht]
  have hi := (integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul C
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0:ℝ)), f t ≤ C*Real.exp (-t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact hb t (mem_Ioi.mp ht).le
  have hif : IntegrableOn f (Ioi (0:ℝ)) := by
    apply hi.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))), hae] with t ht ht'
    simpa only [Real.norm_of_nonneg (hf t (mem_Ioi.mp ht).le)] using ht'
  have H := integral_mono_ae hif hi hae
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at H
  dsimp only [f,C,a] at H
  linarith only [H]

#print axioms momentXiPhi_cosh_le_stretched_exp

end Nuttall
