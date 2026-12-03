import Nuttall.SignedRadixPacking
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- Finite polynomial encoded by the submitted coefficient array. -/
noncomputable def radixPolynomial (n : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range n,C (f i)*X^i

theorem radixPolynomial_coeff (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    (radixPolynomial n f).coeff i = if i<n then f i else 0 := by
  simp only [radixPolynomial,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]

theorem radixPolynomial_degree_le (n : ℕ) (f : ℕ → ℤ) :
    (radixPolynomial n f).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [radixPolynomial_coeff,if_neg (by omega)]

theorem eval_radixPolynomial (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    (radixPolynomial n f).eval b = signedRadixPack b n f := by
  simp [radixPolynomial,eval_finsetSum,signedRadixPack_eq_sum]

/-- Recover a convolution coefficient from a single integer product.
The numerical checker is responsible for a bound excluding digit carries. -/
theorem signedRadixRead_mul_packed {B n m : ℕ} (hB : 0<B) (hn : 0<n) (hm : 0<m)
    (f g : ℕ → ℤ)
    (hcoeff : ∀ i<n+m-1,
      -(B:ℤ) ≤ (radixPolynomial n f*radixPolynomial m g).coeff i ∧
        (radixPolynomial n f*radixPolynomial m g).coeff i < (B:ℤ))
    {i : ℕ} (hi : i<n+m-1) :
    signedRadixRead B i (signedRadixPack (2*(B:ℤ)) n f *
      signedRadixPack (2*(B:ℤ)) m g) =
      (radixPolynomial n f*radixPolynomial m g).coeff i := by
  let P := radixPolynomial n f*radixPolynomial m g
  have hd : P.natDegree < n+m-1 := by
    have H := (natDegree_mul_le (p:=radixPolynomial n f) (q:=radixPolynomial m g)).trans
      (add_le_add (radixPolynomial_degree_le n f) (radixPolynomial_degree_le m g))
    change (radixPolynomial n f*radixPolynomial m g).natDegree < n+m-1
    omega
  have he : signedRadixPack (2*(B:ℤ)) (n+m-1) P.coeff =
      P.eval (2*(B:ℤ)) := by
    rw [signedRadixPack_eq_sum,eval_eq_sum_range' hd]
  rw [← eval_radixPolynomial,← eval_radixPolynomial,← eval_mul]
  change signedRadixRead B i (P.eval _) = P.coeff i
  rw [← he]
  exact signedRadixRead_pack hB hcoeff hi

#print axioms signedRadixRead_mul_packed

end Nuttall
