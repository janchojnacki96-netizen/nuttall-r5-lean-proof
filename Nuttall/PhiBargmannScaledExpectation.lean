import Nuttall.PhiBargmannGaussianExpectation
import Nuttall.PhiBargmannTailEnvelope

namespace Nuttall

/-- At the manuscript's radius, the iterated Gaussian identity specializes
to the exact expectation for the rescaled square-index term. -/
theorem phiBargmann_scaledExpectation_eq {q X : ℝ} (hq : 0 < q) (hX : 0 ≤ X) :
    let ρ := 9/(10*q)
    bargmannGaussianExpectation (-(q-1)*X) (-(q-1)*Real.sqrt (X*ρ)) (-(q*ρ)) =
      (1/(1-q^2*ρ^2))*Real.exp (-2*(q-1)*X+2*(q-1)^2*X*ρ/(1+q*ρ)) := by
  intro ρ
  have Hρ : q*ρ = 9/10 := by
    dsimp [ρ]
    field_simp [hq.ne']
  have hb : |-(q*ρ)| < 1 := by rw [Hρ]; norm_num
  have hr : 0 ≤ ρ := by dsimp [ρ]; positivity
  rw [bargmannGaussianExpectation_eq _ _ _ hb,neg_sq,mul_pow,sub_neg_eq_add,
    mul_pow,neg_sq,Real.sq_sqrt (mul_nonneg hX hr)]
  congr 2 <;> ring

/-- The expected norm of the rescaled exponential has the safety
margin used by the scalar envelope lemma. -/
theorem phiBargmann_scaledExpectation_le {q X : ℝ} (hq : 0 < q) (hX : 0 ≤ X) :
    let ρ := 9/(10*q)
    bargmannGaussianExpectation (-(q-1)*X) (-(q-1)*Real.sqrt (X*ρ)) (-(q*ρ)) ≤
      9*Real.exp (-(q-q⁻¹)*X) :=
  (phiBargmann_scaledExpectation_eq hq hX).trans_le (phiBargmannGaussianMoment_le hq hX)

#print axioms phiBargmann_scaledExpectation_le

end Nuttall
