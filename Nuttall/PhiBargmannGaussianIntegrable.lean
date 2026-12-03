import Nuttall.PhiBargmannScalarGaussian
import Mathlib.MeasureTheory.Integral.Prod

namespace Nuttall

open MeasureTheory
open scoped ENNReal

theorem bargmann_integrable_exp_gaussian_linear {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-a*x^2+2*b*x)) := by
  have H := (measurePreserving_add_right (volume : Measure ℝ) (-(b/a))).integrable_comp_of_integrable
    (integrable_exp_neg_mul_sq ha)
  have E (x : ℝ) : Real.exp (b^2/a) * Real.exp (-a*(x+(-(b/a)))^2) =
      Real.exp (-a*x^2+2*b*x) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ha.ne'] <;> ring
  have H' : Integrable (fun x : ℝ => Real.exp (b^2/a) * Real.exp (-a*(x+(-(b/a)))^2)) :=
    H.const_mul (Real.exp (b^2/a))
  exact H'.congr (Filter.Eventually.of_forall E)

/-- The nonnegative and ordinary integrals of one complex Gaussian
coordinate agree, including its exact mass after completing squares. -/
theorem bargmann_lintegral_gaussian_linear_pair {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (∫⁻ z : ℝ×ℝ,
      ENNReal.ofReal (Real.exp (-a*(z.1^2+z.2^2)+2*b*z.1+2*c*z.2))) =
      ENNReal.ofReal ((Real.pi/a)*Real.exp ((b^2+c^2)/a)) := by
  let g (z : ℝ×ℝ) := Real.exp (-a*(z.1^2+z.2^2)+2*b*z.1+2*c*z.2)
  have E (z : ℝ×ℝ) :
      Real.exp (-a*z.1^2+2*b*z.1)*Real.exp (-a*z.2^2+2*c*z.2) = g z := by
    rw [← Real.exp_add]
    dsimp [g]
    congr 1
    ring
  have hI : Integrable g (volume.prod volume) := by
    have H : Integrable (fun z : ℝ×ℝ =>
        Real.exp (-a*z.1^2+2*b*z.1)*Real.exp (-a*z.2^2+2*c*z.2))
        (volume.prod volume) :=
      (bargmann_integrable_exp_gaussian_linear ha b).mul_prod
        (bargmann_integrable_exp_gaussian_linear ha c)
    exact H.congr (Filter.Eventually.of_forall E)
  change (∫⁻ z, ENNReal.ofReal (g z) ∂(volume.prod volume)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun z => Real.exp_nonneg _)),integral_prod g hI]
  exact congrArg ENNReal.ofReal (integral_exp_gaussian_linear_pair ha b c)

#print axioms bargmann_lintegral_gaussian_linear_pair

end Nuttall
