import Nuttall.SchurFirstCost

namespace Nuttall

open scoped BigOperators

/-- All mode sums use one final upward rounding, so local errors do not
accumulate one output unit per term. -/
def schurSumUnits (D K : ℕ) (W A : ℕ → ℕ) : ℕ :=
  schurCeilUnits D ((∑ n ∈ Finset.Icc 2 K, ((W n*A n:ℕ):ℚ))/(D:ℚ)^2)

theorem schur_weighted_sum_le_units {D K : ℕ} (hD : 0 < D) (W A : ℕ → ℕ)
    (w a : ℕ → ℝ)
    (hw : ∀ n ∈ Finset.Icc 2 K, 0 ≤ w n ∧ w n ≤ (W n:ℝ)/D)
    (ha : ∀ n ∈ Finset.Icc 2 K, a n ≤ (A n:ℝ)/D) :
    (∑ n ∈ Finset.Icc 2 K, w n*a n) ≤ (schurSumUnits D K W A:ℝ)/D := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 2 K, ((W n:ℝ)/D)*((A n:ℝ)/D) := by
      apply Finset.sum_le_sum
      intro n hn
      calc
        _ ≤ w n*((A n:ℝ)/D) := mul_le_mul_of_nonneg_left (ha n hn) (hw n hn).1
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw n hn).2 (by positivity)
    _ = (∑ n ∈ Finset.Icc 2 K, ((W n*A n:ℕ):ℝ))/(D:ℝ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Nat.cast_mul,div_mul_div_comm,pow_two]
    _ ≤ _ := by
      have H := le_schurCeilUnits hD ((∑ n ∈ Finset.Icc 2 K, ((W n*A n:ℕ):ℚ))/(D:ℚ)^2)
      simpa only [schurSumUnits,Rat.cast_div,Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast] using H

def schurOverNUnits (D R B : ℕ) : ℕ :=
  schurCeilUnits D (((B:ℚ)/D)/(2*(R:ℚ)-1))

def schurCorrectionUnits (D R B VC : ℕ) : ℕ :=
  schurCeilUnits D (2*((B:ℚ)/D)/(2*(R:ℚ)-1)*((VC:ℚ)/D))

theorem schur_overN_le_units {D R B l : ℕ} (hD : 0 < D) (hR : 0 < R) (hRl : R ≤ l+1)
    {u : ℝ} (hub : u ≤ (B:ℝ)/D) :
    u/((2:ℝ)*l+1) ≤ (schurOverNUnits D R B:ℝ)/D := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hRl' : (R:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hRl
  calc
    _ ≤ ((B:ℝ)/D)/(2*(R:ℝ)-1) :=
      div_le_div₀ (by positivity) hub (by linarith) (by linarith)
    _ ≤ _ := by
      have H := le_schurCeilUnits hD (((B:ℚ)/D)/(2*(R:ℚ)-1))
      push_cast at H
      exact H

theorem schur_correction_le_units {D R B V l : ℕ} (hD : 0 < D) (hR : 0 < R) (hRl : R ≤ l+1)
    {u v : ℝ} (hu : 0 ≤ u) (hub : u ≤ (B:ℝ)/D) (hv : v ≤ (V:ℝ)/D) :
    2*u/((2:ℝ)*l+1)*v ≤ (schurCorrectionUnits D R B V:ℝ)/D := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hRl' : (R:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hRl
  have huN : 2*u/((2:ℝ)*l+1) ≤ 2*((B:ℝ)/D)/(2*(R:ℝ)-1) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hub (by norm_num)) (by linarith) (by linarith)
  calc
    _ ≤ 2*((B:ℝ)/D)/(2*(R:ℝ)-1)*((V:ℝ)/D) :=
      (mul_le_mul_of_nonneg_left hv (by positivity)).trans
        (mul_le_mul_of_nonneg_right huN (by positivity))
    _ ≤ _ := by
      have H := le_schurCeilUnits hD (2*((B:ℚ)/D)/(2*(R:ℚ)-1)*((V:ℚ)/D))
      push_cast at H
      exact H

#print axioms schur_weighted_sum_le_units
#print axioms schur_overN_le_units
#print axioms schur_correction_le_units

end Nuttall
