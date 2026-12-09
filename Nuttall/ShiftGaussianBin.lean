import Nuttall.ShiftGaussianTaylor
import Mathlib.Data.Nat.Sqrt

namespace Nuttall

open scoped Real

/-- 20-bit scale shared with the finite norm checker. -/
def parityGaussianScale : ℕ := 2^20

private def parityGaussianRoot (i : ℕ) : ℕ :=
  Nat.sqrt (i*parityGaussianScale^2/64)

private theorem parityGaussianRoot_sound (i : ℕ) :
    (parityGaussianRoot i : ℝ) / parityGaussianScale ≤ Real.sqrt ((i:ℝ)/64) := by
  apply Real.le_sqrt_of_sq_le
  have H := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp
    (Nat.sqrt_le' (i*parityGaussianScale^2/64))
  have HR : (parityGaussianRoot i : ℝ)^2*64 ≤ (i:ℝ)*(parityGaussianScale:ℝ)^2 := by
    exact_mod_cast H
  rw [div_pow]
  apply (div_le_iff₀ (by norm_num [parityGaussianScale] : 0 < (parityGaussianScale:ℝ)^2)).2
  linarith only [HR]

/-- Upper bound on the Gaussian angular mean in bin `i/64`.
Below 16 use exact Taylor arithmetic; above 16 use the inverse-root bound.
The output remains rational, so its user can round in the direction required. -/
def parityGaussianBinUpper (i : ℕ) : ℚ :=
  min 1 (if i ≤ 1024 then gaussianTaylorUpper ((i:ℚ)/64) 72 else
    let r := parityGaussianRoot i
    if r = 0 then 1 else 585*(parityGaussianScale:ℚ)/(1000*(r:ℚ)))

theorem shiftAngularGaussianMean_le_binUpper {i : ℕ} {a : ℝ} (hi : (i:ℝ)/64 ≤ a) :
    shiftAngularGaussianMean a ≤ parityGaussianBinUpper i := by
  have ha : 0 ≤ a := (show (0:ℝ) ≤ (i:ℝ)/64 by positivity).trans hi
  have hunit (b : ℝ) (hb : 0 ≤ b) : shiftAngularGaussianMean b ≤ 1 := by
    have H := shiftAngularGaussianMean_anti hb
    refine H.trans_eq ?_
    unfold shiftAngularGaussianMean
    simp only [neg_zero, zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [show 2*π ≠ 0 by positivity]
  have hb := hunit a ha
  have hbin := shiftAngularGaussianMean_anti hi
  unfold parityGaussianBinUpper
  rw [Rat.cast_min, Rat.cast_one, le_min_iff]
  refine ⟨hb, hbin.trans ?_⟩
  split_ifs with hsmall
  · have hsmall' : (i:ℝ) ≤ 1024 := by exact_mod_cast hsmall
    have H := shiftAngularGaussianMean_le_taylorUpper (a := (i:ℚ)/64) (by positivity) 72 (by
      push_cast
      norm_num
      linarith only [hsmall'])
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using H
  · dsimp only
    by_cases hz : parityGaussianRoot i = 0
    · simpa only [ite_eq_left hz, Rat.cast_one] using hunit ((i:ℝ)/64) (by positivity)
    · rw [ite_eq_right hz]
      have hlarge : (16:ℝ) ≤ (i:ℝ)/64 := by
        have HR : (1024:ℝ) ≤ i := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hsmall))
        linarith only [HR]
      have hr : 0 < (parityGaussianRoot i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      unfold shiftAngularGaussianMean
      refine (shiftAngularGaussian_average_le_585 hlarge).trans ?_
      have H := div_le_div_of_nonneg_left (show 0 ≤ (585/1000:ℝ) by norm_num)
        (div_pos hr (by norm_num [parityGaussianScale]))
        (parityGaussianRoot_sound i)
      push_cast
      refine H.trans_eq ?_
      field_simp [hr.ne', show (parityGaussianScale:ℝ) ≠ 0 by norm_num [parityGaussianScale]]

/-- The conservative integer table entry, at the common dyadic scale. -/
def parityGaussianBinUnits (i : ℕ) : ℕ :=
  ⌈(parityGaussianScale:ℚ)*parityGaussianBinUpper i⌉₊

theorem parityGaussianBinUpper_le_units (i : ℕ) :
    (parityGaussianBinUpper i:ℝ) ≤ (parityGaussianBinUnits i:ℝ)/parityGaussianScale := by
  apply (le_div_iff₀ (by norm_num [parityGaussianScale])).2
  rw [mul_comm]
  exact_mod_cast (Nat.le_ceil ((parityGaussianScale:ℚ)*parityGaussianBinUpper i))

theorem shiftAngularGaussianMean_le_binUnits {i : ℕ} {a : ℝ} (hi : (i:ℝ)/64 ≤ a) :
    shiftAngularGaussianMean a ≤ (parityGaussianBinUnits i:ℝ)/parityGaussianScale :=
  (shiftAngularGaussianMean_le_binUpper hi).trans (parityGaussianBinUpper_le_units i)

#print axioms shiftAngularGaussianMean_le_binUpper
#print axioms shiftAngularGaussianMean_le_binUnits

end Nuttall
