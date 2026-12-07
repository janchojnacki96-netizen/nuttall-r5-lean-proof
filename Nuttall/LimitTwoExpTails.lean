import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-! Finite exponential majorants for the integral part and derivative tail of §10. -/

namespace Nuttall.LimitTwo

open scoped BigOperators Nat

theorem factorial_ratio_diagonal_le_exp {x : ℝ} (hx : 0 ≤ x) (S : Finset ℕ) :
    ∑ k ∈ S, (x ^ k / (k ! : ℝ)) ^ 2 ≤ Real.exp (2 * x) := by
  let f (k : ℕ) : ℝ := x ^ k / (k ! : ℝ)
  have hf (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hsum : ∑ k ∈ S, f k ≤ Real.exp x := by
    have hsub : S ⊆ Finset.range (S.sup id + 1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => hf i)).trans (Real.sum_le_exp_of_nonneg hx _)
  change ∑ k ∈ S, (f k)^2 ≤ _
  calc
    _ ≤ ∑ k ∈ S, f k * (∑ j ∈ S, f j) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hf i) hk) (hf k)
    _ = (∑ j ∈ S, f j)^2 := by rw [← Finset.sum_mul, pow_two]
    _ ≤ (Real.exp x)^2 := by gcongr; exact Finset.sum_nonneg (fun i _ => hf i)
    _ = _ := by rw [pow_two, ← Real.exp_add, two_mul]

/-- §10.1 after supplying the coefficient and iterated-integral bounds. -/
theorem integral_terms_le_exp {C E K L : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (a : ℕ) (S : Finset ℕ) (c I : ℕ → ℝ)
    (hc : ∀ k ∈ S, |c k| ≤ E * K ^ (a + k) / ((a + k)! : ℝ))
    (hI : ∀ k ∈ S, |I k| ≤ C * L ^ k / (k ! : ℝ)) :
    ∑ k ∈ S, |c k * I k| ≤
      C * E * K ^ a / (a ! : ℝ) * Real.exp (2 * Real.sqrt (K * L)) := by
  let F : ℝ := C * E * K ^ a / (a ! : ℝ)
  let x := Real.sqrt (K * L)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = K * L := Real.sq_sqrt (mul_nonneg hK hL)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  change _ ≤ F * Real.exp (2 * x)
  calc
    _ ≤ ∑ k ∈ S, F * (x ^ k / (k ! : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hfactNat : a ! * k ! ≤ (a+k)! :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a k)
      have hfact : (a ! : ℝ) * (k ! : ℝ) ≤ ((a+k)! : ℝ) := by exact_mod_cast hfactNat
      rw [abs_mul]
      calc
        _ ≤ (E * K ^ (a+k) / ((a+k)! : ℝ)) * (C * L ^ k / (k ! : ℝ)) := by
          exact mul_le_mul (hc k hk) (hI k hk) (abs_nonneg _) (by positivity)
        _ ≤ (E * K ^ (a+k) / ((a ! : ℝ) * (k ! : ℝ))) * (C * L ^ k / (k ! : ℝ)) := by
          gcongr
        _ = _ := by
          dsimp [F]
          rw [div_pow, ← pow_mul, mul_comm k 2, pow_mul, hx2, mul_pow, pow_add]
          ring
    _ = F * ∑ k ∈ S, (x ^ k / (k ! : ℝ)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_ratio_diagonal_le_exp hx S) hF

/-- Exponential tilting bounds a finite portion of the series tail. -/
theorem factorial_tail_le_tilt {U s : ℝ} (hU : 0 ≤ U) (hs : 1 ≤ s)
    (J : ℕ) (S : Finset ℕ) (hJ : ∀ l ∈ S, J ≤ l) :
    ∑ l ∈ S, U ^ l / (l ! : ℝ) ≤ Real.exp (s * U) / s ^ J := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hpow : 0 < s ^ J := pow_pos hs0 _
  rw [le_div_iff₀ hpow, Finset.sum_mul]
  calc
    _ ≤ ∑ l ∈ S, (s * U) ^ l / (l ! : ℝ) := by
      apply Finset.sum_le_sum
      intro l hl
      rw [mul_pow, div_mul_eq_mul_div, mul_comm (U ^ l)]
      gcongr
      exact hJ l hl
    _ ≤ _ := by
      have hsub : S ⊆ Finset.range (S.sup id + 1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => by positivity)).trans (Real.sum_le_exp_of_nonneg (mul_nonneg hs0.le hU) _)

/-- §10.2 finite series factor with the choice s = J/U. -/
theorem factorial_tail_le_exp_log {U : ℝ} (hU : 0 < U)
    (J : ℕ) (hJU : U ≤ J) (S : Finset ℕ) (hJ : ∀ l ∈ S, J ≤ l) :
    ∑ l ∈ S, U ^ l / (l ! : ℝ) ≤ Real.exp ((J : ℝ) - J * Real.log (J / U)) := by
  have hs : 1 ≤ (J : ℝ) / U := (one_le_div hU).mpr hJU
  have hpos : 0 < (J : ℝ) / U := zero_lt_one.trans_le hs
  calc
    _ ≤ Real.exp ((J / U) * U) / (J / U) ^ J :=
      factorial_tail_le_tilt hU.le hs J S hJ
    _ = _ := by
      have hden : ((J : ℝ) / U) ^ J = Real.exp (J * Real.log (J / U)) := by
        rw [Real.exp_nat_mul, Real.exp_log hpos]
      rw [div_mul_cancel₀ _ hU.ne', hden, ← Real.exp_sub]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.integral_terms_le_exp
#print axioms Nuttall.LimitTwo.factorial_tail_le_exp_log
