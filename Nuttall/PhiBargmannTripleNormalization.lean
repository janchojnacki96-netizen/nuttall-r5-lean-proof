import Nuttall.PhiBargmannAngularProductCoefficient
import Nuttall.PhiBargmannSymmetricCoefficient

namespace Nuttall

open scoped BigOperators

/-- The selected trivariate Taylor terms, multiplied by the row and
column factorials, are exactly the manuscript's symmetric polynomial. -/
theorem bargmannTripleScalar_sum_eq_symmetric (B C : ℂ) (i j : ℕ) :
    (i.factorial:ℂ)*(j.factorial:ℂ) *
      (∑ k ∈ Finset.range (min i j+1), bargmannTripleScalar B B C (i-k,j-k,k)) =
      bargmannSymmetricCoefficient B C i j := by
  rw [bargmannSymmetricCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have H := Finset.mem_range.mp hk
  have hi : k ≤ i := by omega
  have hj : k ≤ j := by omega
  have Qi : (i.choose k:ℂ)*(k.factorial:ℂ)*((i-k).factorial:ℂ) = (i.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have Qj : (j.choose k:ℂ)*(k.factorial:ℂ)*((j-k).factorial:ℂ) = (j.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have fi : ((i-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i-k)
  have fj : ((j-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j-k)
  have fk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have he : i-k+j-k = (i-k)+(j-k) := by omega
  rw [he,pow_add,← Qi,← Qj]
  simp only [bargmannTripleScalar]
  field_simp [fi,fj,fk] <;> ring

#print axioms bargmannTripleScalar_sum_eq_symmetric

end Nuttall
