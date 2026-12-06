import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Factorial normalization of the first-mode moments in §6.
The index n corresponds to integration level p+n+1. -/
namespace Nuttall.LimitTwo
open scoped BigOperators

noncomputable def modeNormalizer (p n : ℕ) : ℝ :=
  ((p+n).factorial : ℝ) * ∏ j ∈ Finset.range p, ((n+j).factorial : ℝ)

noncomputable def modeRatio (p n : ℕ) : ℝ :=
  (p+n+1 : ℝ) * ∏ j ∈ Finset.range p, (n+j+1 : ℝ)

theorem modeNormalizer_pos (p n : ℕ) : 0 < modeNormalizer p n := by
  unfold modeNormalizer
  exact mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)

theorem modeRatio_pos (p n : ℕ) : 0 < modeRatio p n := by
  unfold modeRatio
  exact mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)

theorem modeNormalizer_succ (p n : ℕ) :
    modeNormalizer p (n+1) = modeRatio p n * modeNormalizer p n := by
  unfold modeNormalizer modeRatio
  have E (j : ℕ) : ((n+1+j).factorial : ℝ) =
      (n+j+1 : ℝ) * ((n+j).factorial : ℝ) := by
    rw [show n+1+j = n+j+1 by omega, Nat.factorial_succ]
    push_cast
    rfl
  simp_rw [E, Finset.prod_mul_distrib]
  rw [show p+(n+1) = p+n+1 by omega, Nat.factorial_succ]
  push_cast
  ring

/-- Telescoping exactly the overlapping factors in successive ratios. -/
theorem modeRatio_succ_mul (p n : ℕ) :
    modeRatio p (n+1) * (n+1 : ℝ) = modeRatio p n * (p+n+2 : ℝ) := by
  have E : (∏ j ∈ Finset.range p, ((n:ℝ)+1+j+1)) * (n+1) =
      (∏ j ∈ Finset.range p, ((n:ℝ)+j+1)) * (p+n+1) := by
    calc
      _ = ∏ j ∈ Finset.range (p+1), ((n:ℝ)+j+1) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.prod_range_succ]; ring
  unfold modeRatio
  push_cast
  rw [show (p:ℝ)+(n+1)+1 = p+n+2 by ring, mul_assoc, E]
  ring

theorem modeRatio_succ_le_three (p n : ℕ) (h : p ≤ 2*n+1) :
    modeRatio p (n+1) ≤ 3 * modeRatio p n := by
  have hn : (0:ℝ) < n+1 := by positivity
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [modeRatio_succ_mul]
  have H : (p+n+2 : ℝ) ≤ 3*(n+1) := by
    have HN : p+n+2 ≤ 3*(n+1) := by omega
    exact_mod_cast HN
  calc
    _ ≤ modeRatio p n * (3*(n+1)) :=
      mul_le_mul_of_nonneg_left H (modeRatio_pos p n).le
    _ = _ := by ring

theorem modeNormalizer_two_le_three (p n : ℕ) (h : p ≤ 2*n+1) :
    modeNormalizer p n * modeNormalizer p (n+2) ≤ 3 * modeNormalizer p (n+1)^2 := by
  rw [show n+2 = (n+1)+1 by omega, modeNormalizer_succ p (n+1)]
  have H := mul_le_mul_of_nonneg_right (modeRatio_succ_le_three p n h)
    (mul_nonneg (modeNormalizer_pos p n).le (modeNormalizer_pos p (n+1)).le)
  calc
    _ = modeRatio p (n+1) * (modeNormalizer p n * modeNormalizer p (n+1)) := by ring
    _ ≤ _ := H
    _ = _ := by rw [modeNormalizer_succ p n]; ring

theorem modeNormalizer_three_le_twentySeven (p n : ℕ) (h : p ≤ 2*n+1) :
    modeNormalizer p n * modeNormalizer p (n+3)^2 ≤
      27 * modeNormalizer p (n+2)^3 := by
  have R₀ := modeRatio_succ_le_three p n h
  have R₁ := modeRatio_succ_le_three p (n+1) (by omega)
  have H : modeRatio p (n+2)^2 ≤ 27 * modeRatio p n * modeRatio p (n+1) := by
    calc
      _ ≤ (3 * modeRatio p (n+1))^2 :=
        pow_le_pow_left₀ (modeRatio_pos _ _).le R₁ 2
      _ = (9 * modeRatio p (n+1)) * modeRatio p (n+1) := by ring
      _ ≤ (9 * (3 * modeRatio p n)) * modeRatio p (n+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R₀ (by norm_num))
          (modeRatio_pos _ _).le
      _ = _ := by ring
  rw [show n+3 = (n+2)+1 by omega, modeNormalizer_succ p (n+2)]
  calc
    _ = modeRatio p (n+2)^2 * (modeNormalizer p n * modeNormalizer p (n+2)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right H (by
      exact mul_nonneg (modeNormalizer_pos _ _).le (sq_nonneg _))
    _ = _ := by rw [show n+2 = (n+1)+1 by omega]; rw [modeNormalizer_succ p (n+1),
      modeNormalizer_succ p n]; ring

#print axioms modeNormalizer_succ
#print axioms modeRatio_succ_mul
#print axioms modeNormalizer_two_le_three
#print axioms modeNormalizer_three_le_twentySeven
end Nuttall.LimitTwo
