import Nuttall.SectorToeplitzPrefixCoefficients
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace Nuttall

open scoped BigOperators

/-- The coefficient of a finite product of polynomials is exactly the
coefficient used in the triangular Toeplitz section of the sector proof. -/
theorem sectorToeplitzPrefixCoefficients_eq_polynomial_coeff
    {R : Type*} [CommSemiring R] (P : ℕ → Polynomial R) (n j : ℕ) :
    sectorToeplitzPrefixCoefficients (fun k => (P k).coeff) n j =
      (∏ k ∈ Finset.range n, P k).coeff j := by
  induction n generalizing j with
  | zero =>
    simp [sectorToeplitzPrefixCoefficients, Polynomial.coeff_one]
  | succ n ih =>
    rw [sectorToeplitzPrefixCoefficients, Finset.prod_range_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (∏ k ∈ Finset.range n, P k).coeff a * (P n).coeff b) j]
    simp only [upperToeplitzConvolution, ih]

#print axioms sectorToeplitzPrefixCoefficients_eq_polynomial_coeff

end Nuttall
