import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

namespace Nuttall

open Polynomial
open scoped Polynomial

/-- Exact integer polynomial computed by the negative-jet recurrence
in the supplement. Multiplication by (-1)^k is included here. -/
noncomputable def witnessNegJetPolynomial : ℕ → ℤ[X]
  | 0 => C 2*X^2-C 3*X
  | k+1 => (C 4*X-1)*witnessNegJetPolynomial k-
      C 4*X*derivative (witnessNegJetPolynomial k)

theorem witnessNegJetPolynomial_coeff_zero (k : ℕ) :
    (witnessNegJetPolynomial (k+1)).coeff 0 = -(witnessNegJetPolynomial k).coeff 0 := by
  simp [witnessNegJetPolynomial,sub_mul,mul_assoc,coeff_C_mul,coeff_X_mul]

/-- At each positive index, these are exactly the two updates of the
C++ coefficient vector: a signed diagonal contribution and the
preceding coefficient multiplied by four. -/
theorem witnessNegJetPolynomial_coeff_succ (k j : ℕ) :
    (witnessNegJetPolynomial (k+1)).coeff (j+1) =
      4*(witnessNegJetPolynomial k).coeff j -
      (1+4*((j+1:ℕ):ℤ))*(witnessNegJetPolynomial k).coeff (j+1) := by
  simp [witnessNegJetPolynomial,sub_mul,mul_assoc,coeff_C_mul,coeff_X_mul,coeff_derivative]
  ring

#print axioms witnessNegJetPolynomial_coeff_zero
#print axioms witnessNegJetPolynomial_coeff_succ

end Nuttall
