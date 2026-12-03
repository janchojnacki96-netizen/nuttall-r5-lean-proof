import Nuttall.ShiftCoefficientFormula
import Mathlib.Algebra.Polynomial.BigOperators

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

private theorem bicontent_mul_symm {P Q : (ℝ[X])[X]}
    (hP : ∀ i j, (P.coeff i).coeff j = (P.coeff j).coeff i)
    (hQ : ∀ i j, (Q.coeff i).coeff j = (Q.coeff j).coeff i) (i j : ℕ) :
    ((P*Q).coeff i).coeff j = ((P*Q).coeff j).coeff i := by
  simp only [coeff_mul, finsetSum_coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hP b.1 a.1, hQ b.2 a.2]

private theorem bilinearPolynomial_symm_coeff (a b e : ℝ) (i j : ℕ) :
    ((bilinearPolynomial a b b e).coeff i).coeff j =
      ((bilinearPolynomial a b b e).coeff j).coeff i := by
  by_cases hi₀ : i = 0 <;> by_cases hi₁ : i = 1 <;>
    by_cases hj₀ : j = 0 <;> by_cases hj₁ : j = 1 <;>
    simp_all [bilinearPolynomial, coeff_add, coeff_monomial, coeff_C, coeff_C_mul_X, coeff_X, eq_comm]

theorem bilinearCoeff_symm_core (M : ℕ) (a b e : ℝ) (i j : ℕ) :
    bilinearCoeff M a b b e i j = bilinearCoeff M a b b e j i := by
  induction M generalizing i j with
  | zero =>
    unfold bilinearCoeff
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp_all [coeff_one]
  | succ M ih =>
    unfold bilinearCoeff at *
    simp only [pow_succ]
    exact bicontent_mul_symm ih (bilinearPolynomial_symm_coeff a b e) i j

#print axioms bilinearCoeff_symm_core

end Nuttall
