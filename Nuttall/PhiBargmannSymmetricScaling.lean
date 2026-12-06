import Nuttall.PhiBargmannSymmetricCoefficient

namespace Nuttall

open scoped BigOperators

/-- Scaling both variables by t gives a single factor t^(i+j)
on each normalized coefficient, including on the diagonal term. -/
theorem bargmannSymmetricCoefficient_scale (B C t : ℂ) (i j : ℕ) :
    bargmannSymmetricCoefficient (B*t) (C*t^2) i j =
      t^(i+j)*bargmannSymmetricCoefficient B C i j := by
  rw [bargmannSymmetricCoefficient,bargmannSymmetricCoefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have H := Finset.mem_range.mp hk
  have he : i-k+j-k+2*k = i+j := by omega
  have hp : t^(i-k+j-k) * (t^2)^k = t^(i+j) := by
    rw [← pow_mul,← pow_add,he]
  simp only [mul_pow]
  calc
    _ = (t^(i-k+j-k)*(t^2)^k) *
        ((i.choose k:ℂ)*(j.choose k:ℂ)*(k.factorial:ℂ)*B^(i-k+j-k)*C^k) := by ring
    _ = _ := by rw [hp]

#print axioms bargmannSymmetricCoefficient_scale

end Nuttall
