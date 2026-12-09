import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

private theorem sum_range_real_cast (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_range_real_cast_sq (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)^2) =
      (n:ℝ)*((n:ℝ)-1)*(2*(n:ℝ)-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Under a two-variable Schur monomial law with equal variable
moduli, the uniform difference ranges over `-d,-d+2,…,d`.
This is its exact normalized second moment. -/
theorem schur_pair_uniform_second_moment (d : ℕ) :
    (∑ i ∈ Finset.range (d+1), (2*(i:ℝ)-(d:ℝ))^2) / ((d:ℝ)+1) =
      (d:ℝ)*((d:ℝ)+2)/3 := by
  have H (i : ℕ) : (2*(i:ℝ)-(d:ℝ))^2 =
      4*(i:ℝ)^2-4*(d:ℝ)*(i:ℝ)+(d:ℝ)^2 := by ring
  simp_rw [H]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_range_real_cast_sq, sum_range_real_cast]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h : (d:ℝ)+1 ≠ 0 := by positivity
  field_simp [h] <;> ring

/-- The conditional branch bound can be expressed in terms of the
total exponent `Z` rather than its unknown split into two parts. -/
theorem schur_pair_uniform_second_moment_le {d Z : ℕ} (h : d ≤ Z) :
    (∑ i ∈ Finset.range (d+1), (2*(i:ℝ)-(d:ℝ))^2) / ((d:ℝ)+1) ≤
      ((Z:ℝ)^2+2*(Z:ℝ))/3 := by
  rw [schur_pair_uniform_second_moment]
  have hd : (d:ℝ) ≤ (Z:ℝ) := by exact_mod_cast h
  have hd' : (d:ℝ)+2 ≤ (Z:ℝ)+2 := by linarith
  have H := mul_le_mul hd hd'
    (by positivity : 0 ≤ (d:ℝ)+2) (by positivity : 0 ≤ (Z:ℝ))
  nlinarith only [H]

#print axioms schur_pair_uniform_second_moment
#print axioms schur_pair_uniform_second_moment_le

end Nuttall
