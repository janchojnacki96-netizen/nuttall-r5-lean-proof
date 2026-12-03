import Nuttall.PhiBargmannAngularBessel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped ENNReal

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

theorem bargmannAngular_exp_apply
    (f : C(AddCircle T × AddCircle T, ℂ)) (z : AddCircle T × AddCircle T) :
    (NormedSpace.exp f) z = Complex.exp (f z) := by
  change (ContinuousMap.evalAlgHom ℂ ℂ z) (NormedSpace.exp f) = _
  rw [NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z) _ f, ← Complex.exp_eq_exp_ℂ]
  · rfl
  · exact (ContinuousMap.evalCLM ℂ z).continuous

/-- The angular integrand represented by continuous-map exponentials
is the pointwise exponential at the two unit-circle arguments. -/
def bargmannAngularKernel (A b d c : ℂ) : C(AddCircle T × AddCircle T, ℂ) :=
  Complex.exp A •
    (NormedSpace.exp (b • bargmannAngularMode (1,0)) *
      (NormedSpace.exp (d • bargmannAngularMode (0,1)) *
        NormedSpace.exp (c • bargmannAngularMode (1,1))))

theorem bargmannAngularKernel_apply (A b d c : ℂ) (z : AddCircle T × AddCircle T) :
    bargmannAngularKernel A b d c z =
      Complex.exp (A+b*fourier 1 z.1+d*fourier 1 z.2
        +c*(fourier 1 z.1*fourier 1 z.2)) := by
  simp only [bargmannAngularKernel,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    bargmannAngular_exp_apply,bargmannAngularMode,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    fourier_zero,mul_one,one_mul,smul_eq_mul,Complex.exp_add]
  ring

#print axioms bargmannAngularKernel_apply

end
end Nuttall
