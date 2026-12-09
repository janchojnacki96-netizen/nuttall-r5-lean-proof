import Nuttall.PhiBargmannScalarGaussian

namespace Nuttall

open MeasureTheory

/-- The squared Bargmann-Gaussian weight in real coordinates,
without its normalization by π². This is the ordinary iterated
integral; a separate step identifies it with the coefficient norm. -/
theorem bargmann_iteratedGaussian_integral (A B C : ℝ) (hC : |C| < 1) :
    (∫ x : ℝ, ∫ y : ℝ, ∫ s : ℝ, ∫ t : ℝ,
      Real.exp (2*A-(x^2+y^2)-(s^2+t^2)+2*B*(x+s)+2*C*(x*s-y*t))) =
      Real.pi^2/(1-C^2)*Real.exp (2*A+2*B^2/(1-C)) := by
  let a := 1-C^2
  obtain ⟨hl,hu⟩ := abs_lt.mp hC
  have ha : 0 < a := by
    dsimp [a]
    have H := mul_pos (show 0 < 1-C by linarith) (show 0 < 1+C by linarith)
    nlinarith only [H]
  have hminus : 1-C ≠ 0 := by linarith
  have hplus : 1+C ≠ 0 := by linarith
  have E (x y s t : ℝ) :
      Real.exp (2*A-(x^2+y^2)-(s^2+t^2)+2*B*(x+s)+2*C*(x*s-y*t)) =
      Real.exp (2*A-(x^2+y^2)+2*B*x) *
        Real.exp (-(1:ℝ)*(s^2+t^2)+2*(B+C*x)*s+2*(-C*y)*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have I (x y : ℝ) :
      (∫ s : ℝ, ∫ t : ℝ,
        Real.exp (2*A-(x^2+y^2)-(s^2+t^2)+2*B*(x+s)+2*C*(x*s-y*t))) =
      Real.pi * (Real.exp (2*A+B^2) *
        Real.exp (-a*(x^2+y^2)+2*(B*(1+C))*x+2*0*y)) := by
    simp_rw [E, integral_const_mul, integral_exp_gaussian_linear_pair (show (0:ℝ)<1 by norm_num)]
    simp only [div_one]
    calc
      _ = Real.pi * (Real.exp (2*A-(x^2+y^2)+2*B*x) *
          Real.exp ((B+C*x)^2+(-C*y)^2)) := by ring
      _ = Real.pi * Real.exp ((2*A-(x^2+y^2)+2*B*x)+((B+C*x)^2+(-C*y)^2)) :=
        congrArg (fun z : ℝ => Real.pi*z) (Real.exp_add _ _).symm
      _ = _ := by
        rw [← Real.exp_add]
        congr 2
        dsimp [a]
        ring
  simp_rw [I, integral_const_mul, integral_exp_gaussian_linear_pair ha]
  have H : 2*A+B^2+((B*(1+C))^2+0^2)/a = 2*A+2*B^2/(1-C) := by
    dsimp [a]
    have hn : 1-C^2 ≠ 0 := ha.ne'
    field_simp [hn,hminus] <;> ring
  calc
    _ = (Real.pi*(Real.pi/a)) *
        (Real.exp (2*A+B^2)*Real.exp (((B*(1+C))^2+0^2)/a)) := by ring
    _ = _ := by
      rw [← Real.exp_add,H]
      dsimp [a]
      ring

#print axioms bargmann_iteratedGaussian_integral

end Nuttall
