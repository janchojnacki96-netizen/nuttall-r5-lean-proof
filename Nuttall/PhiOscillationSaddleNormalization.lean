import Nuttall.PhiOscillationTwoSaddleDecomposition
import Nuttall.PhiOscillationSaddleAsymptotic

namespace Nuttall

open Complex Filter
open scoped Topology

/-- The radius denominator and phase loss give an exponential gap relative
to the real part of the saddle value. -/
theorem phiOscillation_relative_contour_exp (k : ℕ) {a γ : ℝ} {w : ℂ}
    (hs : (a:ℂ)*w*exp w = -1) :
    Real.exp ((k:ℝ)*(-a*(exp w).re-γ))/‖w‖^k =
      Real.exp ((k:ℝ)*(1/w-log w).re)*Real.exp (-(k:ℝ)*γ) := by
  have hw : w ≠ 0 := by intro h; simp [h] at hs
  have hs' : -(a:ℂ)*exp w = 1/w := by
    apply (eq_div_iff hw).2
    linear_combination -hs
  have hr : (-a)*(exp w).re = (1/w).re := by
    simpa only [neg_mul, Complex.neg_re, Complex.re_ofReal_mul] using congrArg Complex.re hs'
  rw [Complex.sub_re, Complex.log_re, ← hr, mul_sub, ← Real.exp_add]
  have hlog : Real.exp ((k:ℝ)*Real.log ‖w‖) = ‖w‖^k := by
    rw [Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hw)]
  rw [← hlog, ← Real.exp_sub]
  congr 1
  ring

/-- The usual Gaussian normalization of the coefficient makes the
contribution away from the saddle windows tend to zero. -/
theorem phiOscillation_sqrt_mul_exp_loss_tendsto_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun k : ℝ => Real.sqrt k*Real.exp (-(k*γ))) atTop (𝓝 0) := by
  simpa only [Real.sqrt_eq_rpow, neg_mul, mul_comm _ γ] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) γ hγ

/-- Divide out the real size of the saddle phase, leaving its oscillatory
part as a unit complex factor. -/
theorem phiOscillation_exp_split (k : ℕ) (z : ℂ) :
    exp ((k:ℂ)*z) =
      (Real.exp ((k:ℝ)*z.re):ℂ)*exp (I*((k:ℝ)*z.im:ℝ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  nth_rw 1 [← Complex.re_add_im z]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

#print axioms phiOscillation_relative_contour_exp
#print axioms phiOscillation_sqrt_mul_exp_loss_tendsto_zero
#print axioms phiOscillation_exp_split

end Nuttall
