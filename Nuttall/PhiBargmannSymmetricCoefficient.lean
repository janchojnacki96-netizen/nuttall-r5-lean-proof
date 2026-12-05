import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

noncomputable section

/-- Factorial-normalized symmetric coefficient of exp(B(z+w)+Czw). -/
def bargmannSymmetricCoefficient (B C : ℂ) (i j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (min i j+1),
    (i.choose k:ℂ) * (j.choose k:ℂ) * (k.factorial:ℂ) *
      B^(i-k+j-k) * C^k

/-- The coefficient obtained by taking the two Fourier coefficients
successively agrees with the symmetric finite polynomial. -/
theorem bargmann_symmetricCoefficient_eq_binomial
    (B C : ℂ) (i j : ℕ) :
    (i.factorial:ℂ) * (∑ k ∈ Finset.range (j+1),
      (C^k * B^(j-k) * (j.choose k:ℂ)) *
        (if k ≤ i then B^(i-k) / ((i-k).factorial:ℂ) else 0)) =
    bargmannSymmetricCoefficient B C i j := by
  let f (k : ℕ) : ℂ := (C^k * B^(j-k) * (j.choose k:ℂ)) *
    (if k ≤ i then B^(i-k) / ((i-k).factorial:ℂ) else 0)
  change (i.factorial:ℂ) * (∑ k ∈ Finset.range (j+1), f k) = _
  have E : (∑ k ∈ Finset.range (min i j+1), f k) =
      ∑ k ∈ Finset.range (j+1), f k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right i j))) ?_
    intro k hk hk'
    have hki : ¬ k ≤ i := by
      intro hi
      apply hk'
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_min hi (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
    simp [f,hki]
  rw [← E,Finset.mul_sum,bargmannSymmetricCoefficient]
  apply Finset.sum_congr rfl
  intro k hk
  have H := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hi := H.trans (min_le_left i j)
  have hj := H.trans (min_le_right i j)
  have Q : (i.choose k:ℂ) * (k.factorial:ℂ) * ((i-k).factorial:ℂ) =
      (i.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hfac : ((i-k).factorial:ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (i-k)
  have he : i-k+j-k = (i-k)+(j-k) := by omega
  rw [he,pow_add,← Q]
  simp only [f,if_pos hi]
  field_simp [hfac] <;> ring

#print axioms bargmann_symmetricCoefficient_eq_binomial

end
end Nuttall
