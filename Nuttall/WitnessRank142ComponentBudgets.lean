import Nuttall.WitnessFourierDyadicBudget
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private exp_mul_log_two tenPowerExp_le_dyadic from Nuttall.WitnessFourierDyadicBudget

theorem rank142_arithmetic_dyadic :
    (2:ℝ)^66/(2:ℝ)^5000*Real.exp 832 ≤ (2:ℝ)^(-3728:ℤ) := by
  have H : (832:ℝ) ≤ (1206:ℤ)*Real.log 2 := by
    norm_num
    linarith only [Real.log_two_gt_d9]
  calc
    _ ≤ (2:ℝ)^66/(2:ℝ)^5000*(2:ℝ)^(1206:ℤ) := by
      rw [← exp_mul_log_two]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H) (by positivity)
    _ = _ := by
      change (2:ℝ)^(66:ℤ)/(2:ℝ)^(5000:ℤ)*(2:ℝ)^(1206:ℤ) = _
      rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      congr 1

theorem rank142_alias_dyadic :
    (10:ℝ)^9*Real.exp 832*Real.exp (-Real.pi*32768/24) ≤ (2:ℝ)^(-4632:ℤ) := by
  rw [mul_assoc, ← Real.exp_add, show (832:ℝ)+-Real.pi*32768/24 = -(Real.pi*32768/24-832) by ring]
  apply tenPowerExp_le_dyadic
  have h := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  norm_num
  linarith only [h,hp]

theorem rank142_integral_spatial_dyadic :
    (10:ℝ)^9*Real.exp 832*Real.exp (-60000) ≤ (2:ℝ)^(-84495:ℤ) := by
  rw [mul_assoc, ← Real.exp_add, show (832:ℝ)+(-60000) = -(59168:ℝ) by norm_num]
  apply tenPowerExp_le_dyadic
  have h := Real.log_two_lt_d9
  norm_num
  linarith only [h]

/-- The arithmetic charge for replacing the discrete image terms and
discarding the Nyquist endpoint. The two inequalities from the
quadrature sum remain premises. -/
theorem rank142_discrete_spatial_dyadic {images endpoint : ℝ}
    (hi : images ≤ (2:ℝ)^18*(4*(228*Real.exp (-59936))))
    (he : endpoint ≤ (2:ℝ)^18*(5*(228*Real.exp (-59936)))) :
    images+endpoint ≤ (2:ℝ)^(-3582:ℤ) := by
  calc
    _ ≤ (10:ℝ)^9*Real.exp (-59936) := by
      have h := Real.exp_nonneg (-59936)
      norm_num at hi he ⊢
      linarith only [hi,he,h]
    _ ≤ _ := by
      apply tenPowerExp_le_dyadic
      have h := Real.log_two_lt_d9
      norm_num
      linarith only [h]

theorem rank142_origin_budget_add {a b c d : ℝ}
    (ha : a ≤ (2:ℝ)^(-3728:ℤ)) (hb : b ≤ (2:ℝ)^(-4632:ℤ))
    (hc : c ≤ (2:ℝ)^(-84495:ℤ)) (hd : d ≤ (2:ℝ)^(-3582:ℤ)) :
    a+b+c+d ≤ (2:ℝ)^(-3580:ℤ) := by
  have hpow (k : ℤ) (hk : k≤ -3582) : (2:ℝ)^k ≤ (2:ℝ)^(-3582:ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) hk
  calc
    _ ≤ 4*(2:ℝ)^(-3582:ℤ) := by
      linarith only [ha.trans (hpow _ (by decide)), hb.trans (hpow _ (by decide)),
        hc.trans (hpow _ (by decide)), hd]
    _ = _ := by
      rw [show (4:ℝ) = (2:ℝ)^(2:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      congr 1

#print axioms rank142_arithmetic_dyadic
#print axioms rank142_alias_dyadic
#print axioms rank142_integral_spatial_dyadic
#print axioms rank142_discrete_spatial_dyadic
#print axioms rank142_origin_budget_add

end Nuttall
