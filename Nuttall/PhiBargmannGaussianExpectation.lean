import Nuttall.PhiBargmannKernelNorm
import Nuttall.PhiBargmannIteratedGaussian

namespace Nuttall

open MeasureTheory

/-- The expected squared modulus, expressed as four scalar Gaussian
integrations, with each complex coordinate normalized by π. -/
noncomputable def bargmannGaussianExpectation (A B C : ℝ) : ℝ :=
  (∫ x : ℝ, ∫ y : ℝ, ∫ s : ℝ, ∫ t : ℝ,
    ‖Complex.exp ((A:ℂ)+(B:ℂ)*(⟨x,y⟩:ℂ)+(B:ℂ)*(⟨s,t⟩:ℂ)+
      (C:ℂ)*((⟨x,y⟩:ℂ)*(⟨s,t⟩:ℂ)))‖^2 *
        Real.exp (-(x^2+y^2)-(s^2+t^2)))/Real.pi^2

theorem bargmannGaussianExpectation_eq (A B C : ℝ) (hC : |C| < 1) :
    bargmannGaussianExpectation A B C =
      (1/(1-C^2))*Real.exp (2*A+2*B^2/(1-C)) := by
  unfold bargmannGaussianExpectation
  simp_rw [bargmann_exponential_normSq_density]
  rw [bargmann_iteratedGaussian_integral A B C hC]
  have H := abs_lt.mp hC
  have ha : 1-C^2 ≠ 0 := by
    have H' := mul_pos (show 0 < 1-C by linarith [H.2]) (show 0 < 1+C by linarith [H.1])
    have : 0 < 1-C^2 := by nlinarith only [H']
    exact this.ne'
  field_simp [Real.pi_ne_zero,ha]

#print axioms bargmannGaussianExpectation_eq

end Nuttall
