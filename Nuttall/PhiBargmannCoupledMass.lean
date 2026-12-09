import Nuttall.PhiBargmannGaussianIntegrable
import Nuttall.PhiBargmannGaussianExpectation
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FunProp

namespace Nuttall

open MeasureTheory
open scoped ENNReal

/-- Tonelli version of the exact coupled Gaussian mass. It is
compatible with the nonnegative polar-coordinate transformation. -/
theorem bargmann_coupledPair_lintegral (A B C : ℝ) (hC : |C| < 1) :
    (∫⁻ x : ℝ×ℝ, ∫⁻ y : ℝ×ℝ,
      ENNReal.ofReal (Real.exp (2*A-(x.1^2+x.2^2)-(y.1^2+y.2^2)
        +2*B*(x.1+y.1)+2*C*(x.1*y.1-x.2*y.2)))) =
      ENNReal.ofReal (Real.pi^2*bargmannGaussianExpectation A B C) := by
  let a := 1-C^2
  obtain ⟨hl,hu⟩ := abs_lt.mp hC
  have ha : 0 < a := by
    dsimp [a]
    have H := mul_pos (show 0 < 1-C by linarith) (show 0 < 1+C by linarith)
    nlinarith only [H]
  have E (x y : ℝ×ℝ) :
      Real.exp (2*A-(x.1^2+x.2^2)-(y.1^2+y.2^2)+2*B*(x.1+y.1)
          +2*C*(x.1*y.1-x.2*y.2)) =
        Real.exp (2*A-(x.1^2+x.2^2)+2*B*x.1) *
        Real.exp (-(1:ℝ)*(y.1^2+y.2^2)+2*(B+C*x.1)*y.1+2*(-C*x.2)*y.2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  let v (x : ℝ×ℝ) := -a*(x.1^2+x.2^2)+2*(B*(1+C))*x.1+2*0*x.2
  let k := Real.pi*Real.exp (2*A+B^2)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have I (x : ℝ×ℝ) :
      (∫⁻ y : ℝ×ℝ,
        ENNReal.ofReal (Real.exp (2*A-(x.1^2+x.2^2)-(y.1^2+y.2^2)
          +2*B*(x.1+y.1)+2*C*(x.1*y.1-x.2*y.2)))) =
        ENNReal.ofReal (k*Real.exp (v x)) := by
    simp_rw [E, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    let yfun (y : ℝ×ℝ) := ENNReal.ofReal
      (Real.exp (-(1:ℝ)*(y.1^2+y.2^2)+2*(B+C*x.1)*y.1+2*(-C*x.2)*y.2))
    have hm : Measurable yfun := by dsimp [yfun]; fun_prop
    change (∫⁻ y, ENNReal.ofReal (Real.exp (2*A-(x.1^2+x.2^2)+2*B*x.1))*yfun y) = _
    rw [lintegral_const_mul _ hm]
    unfold yfun
    rw [bargmann_lintegral_gaussian_linear_pair (show (0:ℝ)<1 by norm_num)]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    simp only [div_one]
    dsimp [k,v,a]
    calc
      _ = Real.pi*(Real.exp (2*A-(x.1^2+x.2^2)+2*B*x.1)*
          Real.exp ((B+C*x.1)^2+(-C*x.2)^2)) := by ring
      _ = _ := by
        have E' :
            (2*A-(x.1^2+x.2^2)+2*B*x.1)+((B+C*x.1)^2+(-C*x.2)^2) =
              (2*A+B^2)+(-(1-C^2)*(x.1^2+x.2^2)+2*(B*(1+C))*x.1+2*0*x.2) := by
          ring
        rw [← Real.exp_add, E', Real.exp_add]
        ring
  simp_rw [I,ENNReal.ofReal_mul hk]
  have hv : Measurable (fun x : ℝ×ℝ => ENNReal.ofReal (Real.exp (v x))) := by
    dsimp [v]
    fun_prop
  rw [lintegral_const_mul _ hv]
  dsimp only [v]
  rw [bargmann_lintegral_gaussian_linear_pair ha, ← ENNReal.ofReal_mul hk,
    bargmannGaussianExpectation_eq A B C hC]
  congr 1
  have H : 2*A+B^2+((B*(1+C))^2+0^2)/a = 2*A+2*B^2/(1-C) := by
    dsimp [a]
    have hn : 1-C^2 ≠ 0 := ha.ne'
    have hm : 1-C ≠ 0 := by linarith
    field_simp [hn,hm] <;> ring
  dsimp [k]
  calc
    _ = (Real.pi*(Real.pi/a)) *
      (Real.exp (2*A+B^2)*Real.exp (((B*(1+C))^2+0^2)/a)) := by ring
    _ = _ := by rw [← Real.exp_add,H]; dsimp [a]; ring

#print axioms bargmann_coupledPair_lintegral

end Nuttall
