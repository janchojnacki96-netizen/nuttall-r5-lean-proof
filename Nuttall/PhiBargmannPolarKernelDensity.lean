import Nuttall.PhiBargmannDoublePolar
import Nuttall.PhiBargmannAngularKernel
import Nuttall.PhiBargmannComplexGaussian

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- A polar restriction of the Cartesian density is the angular energy
times the independent radial Gaussian factors. -/
theorem bargmannComplexGaussian_polar_kernel (A B C r s : ℝ)
    (θ : AddCircle T × AddCircle T) :
    bargmannComplexGaussian A B C ((r:ℂ)*fourier 1 θ.1) ((s:ℂ)*fourier 1 θ.2) =
      ‖bargmannAngularKernel (A:ℂ) ((B:ℂ)*(r:ℂ)) ((B:ℂ)*(s:ℂ))
        ((C:ℂ)*(r:ℂ)*(s:ℂ)) θ‖^2 * Real.exp (-(r^2)-(s^2)) := by
  let z := (r:ℂ)*fourier 1 θ.1
  let w := (s:ℂ)*fourier 1 θ.2
  have E : (A:ℂ)+(B:ℂ)*z+(B:ℂ)*w+(C:ℂ)*(z*w) =
      (A:ℂ)+((B:ℂ)*(r:ℂ))*fourier 1 θ.1+((B:ℂ)*(s:ℂ))*fourier 1 θ.2+
        ((C:ℂ)*(r:ℂ)*(s:ℂ))*(fourier 1 θ.1*fourier 1 θ.2) := by
    dsimp [z,w]
    ring
  have hf (u : AddCircle T) : ‖fourier 1 u‖ = 1 := Circle.norm_coe _
  have nz : ‖z‖^2 = r^2 := by
    change ‖(r:ℂ)*fourier 1 θ.1‖^2 = r^2
    simp only [norm_mul,hf,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have nw : ‖w‖^2 = s^2 := by
    change ‖(s:ℂ)*fourier 1 θ.2‖^2 = s^2
    simp only [norm_mul,hf,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [bargmannAngularKernel_apply,← E,Complex.norm_exp,← Real.exp_nat_mul,← Real.exp_add]
  change bargmannComplexGaussian A B C z w = _
  rw [bargmannComplexGaussian,nz,nw]
  congr 1
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  push_cast
  ring

#print axioms bargmannComplexGaussian_polar_kernel

end
end Nuttall
