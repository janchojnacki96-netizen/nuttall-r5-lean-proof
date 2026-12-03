import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nuttall

open MeasureTheory Set

/-- Under the normalized complex Gaussian, the radial integration
against (2r\exp(-r^2)\,dr) supplies the factorial for mode n. -/
theorem bargmann_radial_factorial (n : ℕ) :
    (∫ r : ℝ in Ioi 0, (2*r)*((r^2)^n*Real.exp (-(r^2)))) = (n.factorial:ℝ) := by
  have E := integral_comp_rpow_Ioi_of_pos
    (g := fun x : ℝ => x^n*Real.exp (-x)) (p := (2:ℝ)) (by norm_num)
  rw [show (2:ℝ)-1 = 1 by norm_num] at E
  have H (x : ℝ) : x^(2:ℝ) = x^(2:ℕ) := by
    exact_mod_cast Real.rpow_natCast x 2
  simp only [Real.rpow_one,H,smul_eq_mul] at E
  rw [E, ← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change x^n * Real.exp (-x) = Real.exp (-x) * x^((n:ℝ)+1-1)
  rw [add_sub_cancel_right,Real.rpow_natCast,mul_comm]

#print axioms bargmann_radial_factorial

end Nuttall
