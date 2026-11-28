import Nuttall.PhiOscillationLocalExpansion

namespace Nuttall

open Complex

/-- The critical saddle height is the reference exponent on the two
fixed contours used away from the saddle range. -/
theorem phiOscillation_critical_height {w : ℂ → ℂ}
    (hw : w 0 = ((Real.pi/2:ℝ):ℂ)*I) :
    (phiOscillationSaddleValue w 0).re = -Real.log (Real.pi/2) := by
  let R := Real.pi/2
  have hR : 0 < R := Real.pi_div_two_pos
  have hre : (w 0).re = 0 := by simp [hw, Complex.mul_re]
  have hn : ‖w 0‖ = R := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one, abs_of_pos hR]
  rw [phiOscillationSaddleValue, Complex.sub_re, Complex.inv_re, Complex.log_re, hre, hn,
    zero_div, zero_sub]

#print axioms phiOscillation_critical_height

end Nuttall
