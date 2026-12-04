import Nuttall.MomentXiThetaMellinLog
import Nuttall.MomentXiThetaActualIntegral

namespace Nuttall

open Complex Set MeasureTheory

private theorem xi_exp_mul_Theta_integrable (w : ℝ) :
    IntegrableOn (fun t => Real.exp (w*t) * momentXiTheta t) (Ioi 0) := by
  have HC : Continuous momentXiTheta := (show Differentiable ℝ momentXiTheta from
    fun t => (momentXiTheta_hasDerivAt t).differentiableAt).continuous
  refine (momentXi_integrable_and_tendsto_of_tail_le (M:=1*32)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul HC) ?_).1
  apply momentXi_weighted_superexp_tail (K:=32) (M:=1) (w:=w) (by norm_num) (by norm_num)
  · intro t ht
    have hJ := (momentXiTheta_le_auxiliary_div_pi t ht).trans
      (div_le_self (auxiliaryTheta_nonneg t) (by linarith only [Real.pi_gt_three]))
    have hA := (auxiliaryTheta_le_phi t ht).trans (phi_le_witness_doubleExp ht)
    have hProd := mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ Real.pi by linarith only [Real.pi_gt_three]) (Real.exp_nonneg (4*t))
    rw [Real.norm_eq_abs, abs_of_nonneg (momentXiTheta_nonneg t)]
    exact hJ.trans (hA.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hProd])) (by norm_num)))
  · intro t ht
    change ‖Real.exp (w*t)‖ ≤ 1 * Real.exp (|w| * t)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), one_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self w) ht)

/-- Link the half-axis real theta integral to Mathlib's completed zeta
with the polar terms subtracted. -/
theorem completedRiemannZeta₀_eq_momentXiTheta (s : ℝ) :
    completedRiemannZeta₀ (s : ℂ) =
      (8 * (∫ t in Ioi (0:ℝ), momentXiCosh (2*s-1) t * momentXiTheta t) : ℝ) := by
  rw [completedRiemannZeta₀_eq_logarithmic_halves, integral_complex_ofReal, integral_complex_ofReal]
  norm_cast
  let w := 2*s-1
  change 2 * ((_ : ℝ) + _) = 8 * (∫ t in Ioi (0:ℝ), momentXiCosh w t * momentXiTheta t)
  simp_rw [mul_assoc, integral_const_mul]
  have h := integral_add (xi_exp_mul_Theta_integrable w) (xi_exp_mul_Theta_integrable (-w))
  have hC : (∫ t in Ioi (0:ℝ), (Real.exp (w*t)*momentXiTheta t +
      Real.exp (-w*t)*momentXiTheta t)) =
      2 * (∫ t in Ioi (0:ℝ), momentXiCosh w t*momentXiTheta t) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    change Real.exp (w*t)*momentXiTheta t + Real.exp (-w*t)*momentXiTheta t =
      2 * (Real.cosh (w*t)*momentXiTheta t)
    rw [Real.cosh_eq, show -w*t = -(w*t) by ring]
    ring
  change (∫ t in Ioi (0:ℝ), (Real.exp (w*t)*momentXiTheta t +
       Real.exp (-w*t)*momentXiTheta t)) =
     (∫ t in Ioi (0:ℝ), Real.exp (w*t)*momentXiTheta t) +
       (∫ t in Ioi (0:ℝ), Real.exp (-w*t)*momentXiTheta t) at h
  change 2 * (2*(∫ t in Ioi (0:ℝ), Real.exp (w*t)*momentXiTheta t) +
    2*(∫ t in Ioi (0:ℝ), Real.exp (-w*t)*momentXiTheta t)) = _
  rw [show ∀ a b : ℝ, 2 * (2*a+2*b) = 4*(a+b) by intros; ring, ← h, hC]
  ring

/-- The kernel transform equals the entire regularization of the
classical completed xi function on the real axis. -/
theorem momentXiPhi_eq_regularized_xi (s : ℝ) :
    (8 * (∫ t in Ioi (0:ℝ), momentXiCosh (2*s-1) t * W5.Phi t) : ℝ) =
      1/2 + (s : ℂ) * ((s : ℂ)-1) * completedRiemannZeta₀ (s : ℂ) / 2 := by
  rw [completedRiemannZeta₀_eq_momentXiTheta s, momentXiTheta_actual_integral]
  push_cast
  ring

#print axioms completedRiemannZeta₀_eq_momentXiTheta
#print axioms momentXiPhi_eq_regularized_xi

end Nuttall
