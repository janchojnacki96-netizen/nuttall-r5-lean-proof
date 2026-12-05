import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nuttall

/-- The conservative positive-index radii in §5 have a simple dyadic
upper bound. This does not identify any integer midpoint with the
actual FFT quadrature, or cover negative-index derivative data. -/
noncomputable def paperPositiveWitnessRadius (A B : ℝ) (P : ℤ) : ℝ :=
  Real.exp A * ((10:ℝ)^9*Real.exp (-B) + (10:ℝ)^9*Real.exp (-60000) + (2:ℝ)^P)

private theorem exp_mul_log_two (n : ℤ) : Real.exp ((n:ℝ)*Real.log 2) = (2:ℝ)^n := by
  rw [← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm]

private theorem tenPowerExp_le_dyadic {x : ℝ} (n : ℤ)
    (hx : (30:ℝ)*Real.log 2-x ≤ (n:ℝ)*Real.log 2) :
    (10:ℝ)^9*Real.exp (-x) ≤ (2:ℝ)^n := by
  calc
    _ ≤ (2:ℝ)^(30:ℤ)*Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
    _ = Real.exp ((30:ℝ)*Real.log 2-x) := by
      rw [← exp_mul_log_two,sub_eq_add_neg,Real.exp_add]
      norm_num
    _ ≤ Real.exp ((n:ℝ)*Real.log 2) := Real.exp_le_exp.mpr hx
    _ = _ := exp_mul_log_two n

private theorem paperPositiveWitnessRadius_le {A B : ℝ} (g p : ℤ)
    (hA : A ≤ (g:ℝ)*Real.log 2+1/3)
    (hB : (30:ℝ)*Real.log 2-B ≤ ((p-3:ℤ):ℝ)*Real.log 2)
    (hS : (30:ℝ)*Real.log 2-60000 ≤ ((p-3:ℤ):ℝ)*Real.log 2) :
    paperPositiveWitnessRadius A B p ≤ (2:ℝ)^(g+p+1) := by
  have h₃ : Real.exp (1/3) ≤ (3:ℝ)/2 := by
    have H := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<3/2 by norm_num)
    have hlog : (1:ℝ)/3 ≤ Real.log (3/2) := by
      norm_num at H ⊢
      linarith only [H]
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by norm_num))
  have hgrow : Real.exp A ≤ (3/2)*(2:ℝ)^g := by
    calc
      _ ≤ Real.exp ((g:ℝ)*Real.log 2+1/3) := Real.exp_le_exp.mpr hA
      _ = Real.exp (1/3)*(2:ℝ)^g := by
        rw [Real.exp_add,exp_mul_log_two,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  have hB' := tenPowerExp_le_dyadic (p-3) hB
  have hS' := tenPowerExp_le_dyadic (p-3) hS
  have hfrac : (2:ℝ)^(p-3) = (2:ℝ)^p/8 := by
    rw [zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
    norm_num
  have hsum : (10:ℝ)^9*Real.exp (-B)+(10:ℝ)^9*Real.exp (-60000)+(2:ℝ)^p ≤
      (5/4)*(2:ℝ)^p := by
    rw [hfrac] at hB' hS'
    linarith only [hB',hS']
  unfold paperPositiveWitnessRadius
  calc
    _ ≤ ((3/2)*(2:ℝ)^g)*((5/4)*(2:ℝ)^p) :=
      mul_le_mul hgrow hsum (by positivity) (by positivity)
    _ = (15/8)*(2:ℝ)^(g+p) := by
      rw [zpow_add₀ (by norm_num : (2:ℝ)≠0)]
      ring
    _ ≤ 2*(2:ℝ)^(g+p) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
      rw [zpow_add₀ (by norm_num : (2:ℝ)≠0) (g+p) 1,zpow_one,mul_comm]

theorem paperPositiveWitnessRadius_rank142_le :
    paperPositiveWitnessRadius 832 (Real.pi*32768/24) (-4780) ≤ (2:ℝ)^(-3579:ℤ) := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  have H := paperPositiveWitnessRadius_le (A:=832) (B:=Real.pi*32768/24) 1200 (-4780)
    (by norm_num; linarith only [h])
    (by norm_num; linarith only [h',hp])
    (by norm_num; linarith only [h'])
  exact H

theorem paperPositiveWitnessRadius_rank500_le :
    paperPositiveWitnessRadius 1600 (Real.pi*131072/48) (-8756) ≤ (2:ℝ)^(-6447:ℤ) := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  have H := paperPositiveWitnessRadius_le (A:=1600) (B:=Real.pi*131072/48) 2308 (-8756)
    (by norm_num; linarith only [h])
    (by norm_num; linarith only [h',hp])
    (by norm_num; linarith only [h'])
  exact H

#print axioms paperPositiveWitnessRadius_rank142_le
#print axioms paperPositiveWitnessRadius_rank500_le

end Nuttall
