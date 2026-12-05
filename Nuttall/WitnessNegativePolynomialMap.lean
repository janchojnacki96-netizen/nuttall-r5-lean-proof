import Nuttall.WitnessNegativePolynomialInteger
import Nuttall.AuxiliaryDerivativePolynomials

namespace Nuttall

open Polynomial
open scoped Polynomial

private noncomputable def jetPolynomialStep (c : ℝ) (P : ℝ[X]) : ℝ[X] :=
  (C 4*X-C c)*P-C 4*X*derivative P

private theorem jetPolynomialStep_sub (c : ℝ) (P Q : ℝ[X]) :
    jetPolynomialStep c (P-Q) = jetPolynomialStep c P-jetPolynomialStep c Q := by
  simp only [jetPolynomialStep,derivative_sub]
  ring

private theorem negJetStep_factor (Q : ℝ[X]) :
    jetPolynomialStep 1 (C (1/2)*X*Q) = C (1/2)*X*jetPolynomialStep 5 Q := by
  simp only [jetPolynomialStep,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,mul_one]
  rw [show (C (5:ℝ):ℝ[X]) = C 1+C 4 by rw [← map_add]; norm_num]
  ring

private theorem auxiliaryDerivativePolynomial_succ_step (k : ℕ) :
    auxiliaryDerivativePolynomial (k+1) = jetPolynomialStep 5 (auxiliaryDerivativePolynomial k) := rfl

/-- The actual polynomials from the manuscript are exactly the signed
auxiliary-jet polynomials after taking out one theta coordinate. -/
theorem map_witnessNegJetPolynomial (k : ℕ) :
    (witnessNegJetPolynomial k).map (Int.castRingHom ℝ) =
      C (1/2)*X*(auxiliaryDerivativePolynomial (k+1)-auxiliaryDerivativePolynomial k) := by
  induction k with
  | zero =>
    simp [witnessNegJetPolynomial,auxiliaryDerivativePolynomial]
    ring_nf
    have H₃ : C (1/2:ℝ) + C (1/2:ℝ) * C 5 = (3:ℝ[X]) := by
      rw [← map_mul, ← map_add]
      norm_num
      exact map_natCast (C : ℝ →+* ℝ[X]) 3
    have H₂ : C (1/2:ℝ) * C 4 = (2:ℝ[X]) := by
      rw [← map_mul]
      norm_num
      exact map_natCast (C : ℝ →+* ℝ[X]) 2
    linear_combination X * H₃ - X^2 * H₂
  | succ k ih =>
    simp only [witnessNegJetPolynomial,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,← Polynomial.derivative_map]
    change jetPolynomialStep 1 ((witnessNegJetPolynomial k).map (Int.castRingHom ℝ)) = _
    rw [ih,negJetStep_factor,jetPolynomialStep_sub,← auxiliaryDerivativePolynomial_succ_step,
      ← auxiliaryDerivativePolynomial_succ_step]

#print axioms map_witnessNegJetPolynomial

end Nuttall
