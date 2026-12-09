import Nuttall.SignedRadixConvolution

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- Write a convolution coefficient with exactly one pass over the first array. -/
theorem radixPolynomial_mul_coeff (n m : ℕ) (f g : ℕ → ℤ) (i : ℕ) :
    (radixPolynomial n f*radixPolynomial m g).coeff i =
      (∑ j ∈ Finset.range n, f j * (if (j ≤ i) ∧ (i - j < m) then g (i-j) else 0)) := by
  let G (j : ℕ) : ℤ := f j * (if (j ≤ i) ∧ (i - j < m) then g (i-j) else 0)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [radixPolynomial_coeff]
  change _ = ∑ j ∈ Finset.range n, G j
  by_cases hn : n ≤ i+1
  · let Q (j : ℕ) : ℤ := (if j < n then f j else 0)*(if i - j < m then g (i-j) else 0)
    change (∑ j ∈ Finset.range (i+1),Q j) = _
    rw [← Finset.sum_subset (f:=Q) (Finset.range_mono hn) (fun j _ h => by
      have h₂ : ¬ j < n := by simpa using h
      simp [Q,h₂])]
    apply Finset.sum_congr rfl
    intro j hj
    have hj₁ : j < n := Finset.mem_range.mp hj
    have hji : j ≤ i := by omega
    simp [Q,G,hj₁,hji]
  · have hh : i+1 ≤ n := by omega
    rw [← Finset.sum_subset (Finset.range_mono hh) (fun j hj h => by
      have h₁ : ¬ j ≤ i := by simpa [Nat.lt_succ_iff] using h
      simp [G,h₁])]
    apply Finset.sum_congr rfl
    intro j hj
    have hj₁ : j < i + 1 := Finset.mem_range.mp hj
    have hji : j ≤ i := by omega
    have hjn : j < n := by omega
    simp [G,hji,hjn]

/-- Row one-norm times entry max-norm bounds the largest possible digit. -/
theorem abs_radixPolynomial_mul_coeff_le (n m : ℕ) (f g : ℕ → ℤ) (i : ℕ)
    {U V : ℤ} (hV : 0 ≤ V) (hf : ∑ j ∈ Finset.range n, |f j| ≤ U)
    (hg : ∀ j < m, |g j| ≤ V) :
    |(radixPolynomial n f*radixPolynomial m g).coeff i| ≤ U * V := by
  rw [radixPolynomial_mul_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range n, |f j| * V := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      split
      · rename_i h
        exact hg _ h.2
      · simpa only [abs_zero] using hV
    _ = (∑ j ∈ Finset.range n, |f j|)* V := (Finset.sum_mul ..).symm
    _ ≤ U* V := mul_le_mul_of_nonneg_right hf hV

#print axioms abs_radixPolynomial_mul_coeff_le

end Nuttall
