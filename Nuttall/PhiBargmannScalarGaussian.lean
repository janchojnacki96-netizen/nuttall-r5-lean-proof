import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

namespace Nuttall

open MeasureTheory

/-- Scalar completion of the square for the Bargmann-Gaussian tail
calculation. The shift is a translation on all of the real line. -/
theorem integral_exp_gaussian_linear {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, Real.exp (-a*x^2+2*b*x)) =
      Real.exp (b^2/a) * Real.sqrt (Real.pi/a) := by
  calc
    _ = ∫ x : ℝ, Real.exp (b^2/a) * Real.exp (-a*(x+(-(b/a)))^2) := by
      congr 1
      funext x
      rw [← Real.exp_add]
      congr 1
      field_simp [ha.ne'] <;> ring
    _ = _ := by
      rw [integral_const_mul, integral_add_right_eq_self (fun x : ℝ => Real.exp (-a*x^2)),
        integral_gaussian]

/-- Integrating one complex coordinate can be done by integrating its
two real coordinates, with no multidimensional diagonalization. -/
theorem integral_exp_gaussian_linear_pair {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (∫ x : ℝ, ∫ y : ℝ, Real.exp (-a*(x^2+y^2)+2*b*x+2*c*y)) =
      (Real.pi/a)*Real.exp ((b^2+c^2)/a) := by
  have E (x y : ℝ) :
      Real.exp (-a*(x^2+y^2)+2*b*x+2*c*y) =
        Real.exp (-a*x^2+2*b*x) * Real.exp (-a*y^2+2*c*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [E, integral_const_mul, integral_mul_const, integral_exp_gaussian_linear ha]
  rw [add_div, Real.exp_add]
  have H := Real.sq_sqrt (le_of_lt (div_pos Real.pi_pos ha))
  nlinarith only [H, congrArg (fun z : ℝ => z * (Real.exp (b^2/a) * Real.exp (c^2/a))) H]

#print axioms integral_exp_gaussian_linear_pair

end Nuttall
