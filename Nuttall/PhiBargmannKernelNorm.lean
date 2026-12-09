import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

namespace Nuttall

/-- Write out the real exponent of the squared modulus of the
two-variable exponential after inserting its Gaussian weight. -/
theorem bargmann_exponential_normSq_density (A B C x y s t : ℝ) :
    let U : ℂ := ⟨x,y⟩
    let V : ℂ := ⟨s,t⟩
    ‖Complex.exp ((A:ℂ)+(B:ℂ)*U+(B:ℂ)*V+(C:ℂ)*(U*V))‖^2 *
      Real.exp (-(x^2+y^2)-(s^2+t^2)) =
      Real.exp (2*A-(x^2+y^2)-(s^2+t^2)+2*B*(x+s)+2*C*(x*s-y*t)) := by
  intro U V
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [U,V,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  push_cast
  ring

#print axioms bargmann_exponential_normSq_density

end Nuttall
