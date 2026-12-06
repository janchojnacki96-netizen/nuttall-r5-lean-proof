import Nuttall.MomentXiThetaActualIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Nuttall

open MeasureTheory Set

/-- Identify the real even-power coefficients of the actual kernel transform.
The use of the positive half-axis is essential for the nonnegative majorant. -/
theorem hasSum_momentXiPhi_cosh (w : ℝ) :
    HasSum (fun j : ℕ => (8*4^j *
      (∫ t in Ioi (0:ℝ), t^(2*j) * W5.Phi t) / ((2*j).factorial:ℝ)) * w^(2*j))
      (8*(∫ t in Ioi (0:ℝ), momentXiCosh (2*w) t * W5.Phi t)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let A (j : ℕ) (t : ℝ) := ((2*w*t)^(2*j) / ((2*j).factorial:ℝ)) * W5.Phi t
  let f (t : ℝ) := momentXiCosh (2*w) t * W5.Phi t
  have HC : Continuous W5.Phi := W5.Phi_differentiable.continuous
  have Hc : Continuous (momentXiCosh (2*w)) := (show Differentiable ℝ _ from
    fun t => (momentXiCosh_hasDerivAt (2*w) t).differentiableAt).continuous
  have hPhi (t : ℝ) (ht : 0 ≤ t) :
      ‖W5.Phi t‖ ≤ 32 * Real.exp (t - Real.exp (4*t)) := by
    have H := phi_le_witness_doubleExp ht
    have hp := mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ Real.pi by linarith only [Real.pi_gt_three]) (Real.exp_nonneg (4*t))
    rw [Real.norm_eq_abs,abs_of_nonneg (W5.Phi_pos t ht).le]
    exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hp])) (by norm_num))
  have hCosh (t : ℝ) (ht : 0 ≤ t) :
      ‖momentXiCosh (2*w) t‖ ≤ 1 * Real.exp (|2*w| * t) := by
    have h₁ := Real.exp_le_exp.mpr (le_abs_self ((2*w)*t))
    have h₂ := Real.exp_le_exp.mpr (neg_le_abs ((2*w)*t))
    have ha : |2*w| * t = |2*w*t| := by
      calc
        |2*w| * t = |2*w| * |t| := by rw [abs_of_nonneg ht]
        _ = |2*w*t| := (abs_mul (2*w) t).symm
    rw [Real.norm_eq_abs, momentXiCosh, abs_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq,
      one_mul, ha]
    linarith only [h₁,h₂]
  have hi : Integrable f μ :=
    (momentXi_integrable_and_tendsto_of_tail_le (Hc.mul HC)
      (momentXi_weighted_superexp_tail (by norm_num) (by norm_num) hPhi hCosh)).1
  have hs (t : ℝ) : HasSum (fun j => A j t) (f t) :=
    (Real.hasSum_cosh (2*w*t)).mul_right (W5.Phi t)
  have he (j : ℕ) : AEStronglyMeasurable (A j) μ := by
    dsimp [A]
    exact (show Continuous _ by fun_prop).aestronglyMeasurable
  have hn (j : ℕ) : ∀ᵐ t ∂μ, ‖A j t‖ ≤ A j t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have hpow : 0 ≤ (2*w*t)^(2*j) := by rw [pow_mul]; positivity
    have hA : 0 ≤ A j t := mul_nonneg (div_nonneg hpow (by positivity))
      (W5.Phi_pos t (mem_Ioi.mp ht).le).le
    rw [Real.norm_eq_abs,abs_of_nonneg hA]
  have hdom : Integrable (fun t => ∑' j, A j t) μ := by
    simpa only [show (fun t => ∑' j, A j t) = f from funext (fun t => (hs t).tsum_eq)] using hi
  have H := (hasSum_integral_of_dominated_convergence A he hn
    (Filter.Eventually.of_forall (fun t => (hs t).summable)) hdom
    (Filter.Eventually.of_forall hs)).mul_left (8:ℝ)
  convert H using 1
  ext j
  have hpoint (t : ℝ) : A j t =
      ((4:ℝ)^j * w^(2*j) / ((2*j).factorial:ℝ)) * (t^(2*j)*W5.Phi t) := by
    dsimp [A]
    rw [mul_pow,mul_pow, pow_mul (2:ℝ) 2 j]
    norm_num
    ring
  simp_rw [hpoint,integral_const_mul]
  ring

#print axioms hasSum_momentXiPhi_cosh

end Nuttall
