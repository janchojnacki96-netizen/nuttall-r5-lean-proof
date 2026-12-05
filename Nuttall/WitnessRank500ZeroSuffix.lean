import Nuttall.PointWitnessRealTail
import W5.PhiPositivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Nuttall

private theorem exp_eight_point_four_ge : (4300:ℝ) ≤ Real.exp (42/5) := by
  have H := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 42/5 by norm_num) 16
  refine le_trans ?_ H
  norm_num [Finset.sum_range_succ]

/-- At the rank-500 scale a much earlier cutoff than the manuscript's
generator cutoff is valid. This saves checking nearly 16,000 zero nodes. -/
theorem rank500_scaled_phi_small {t a : ℝ} (ht : (21/10:ℝ) ≤ t)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : |a*W5.Phi t| ≤ (2:ℝ)^(-9000:ℤ) := by
  let u := t-21/10
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have ht₀ : 0 ≤ t := (by norm_num : (0:ℝ)≤21/10).trans ht
  have he : 4300*(1+4*u) ≤ Real.exp (4*t) := by
    rw [show 4*t = 42/5+4*u by dsimp [u]; ring,Real.exp_add]
    refine mul_le_mul exp_eight_point_four_ge ?_ (by positivity) (Real.exp_nonneg _)
    linarith only [Real.add_one_le_exp (4*u)]
  have hp : (3:ℝ)*Real.exp (4*t) ≤ Real.pi*Real.exp (4*t) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.exp_nonneg _)
  have he' : (3:ℝ)*(4300*(1+4*u)) ≤ 3*Real.exp (4*t) :=
    mul_le_mul_of_nonneg_left he (by norm_num)
  have hb : t-Real.pi*Real.exp (4*t)/2 ≤ -6400 := by
    dsimp [u] at hu he'
    linarith only [hu, he', hp]
  have hlog : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hc : Real.exp ((32:ℝ)-6400) ≤ (2:ℝ)^(-9000:ℤ) := by
    rw [← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    apply Real.exp_le_exp.mpr
    linarith only [hlog]
  have hφ := (W5.Phi_pos t ht₀).le
  rw [abs_of_nonneg (mul_nonneg ha hφ)]
  calc
    _ ≤ W5.Phi t := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha' hφ
    _ ≤ 32*Real.exp (t-Real.pi*Real.exp (4*t)/2) := phi_le_witness_doubleExp ht₀
    _ ≤ 32*Real.exp (-6400) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by norm_num)
    _ ≤ Real.exp 32*Real.exp (-6400) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (32:ℝ)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add,sub_eq_add_neg]
    _ ≤ _ := hc

theorem rank500_mass_zero_suffix_short (mass : ℕ → ℤ)
    (hprefix : ∀ j : ℕ, j<22938 →
      |(mass j:ℝ)/(2:ℝ)^9000-(12/131072:ℝ)*W5.Phi ((j:ℝ)*(12/131072))| ≤
        1024/(2:ℝ)^9000)
    (hzero : ∀ j : ℕ, 22938≤j → j<65556 → mass j=0) :
    ∀ j : ℕ, j<65556 →
      |(mass j:ℝ)/(2:ℝ)^9000-(12/131072:ℝ)*W5.Phi ((j:ℝ)*(12/131072))| ≤
        1024/(2:ℝ)^9000 := by
  intro j hj
  by_cases h : j<22938
  · exact hprefix j h
  · have H : (22938:ℝ) ≤ (j:ℝ) := by exact_mod_cast (le_of_not_gt h)
    have ht : (21/10:ℝ) ≤ (j:ℝ)*(12/131072) := by
      have hh := mul_le_mul_of_nonneg_right H (by norm_num : (0:ℝ)≤12/131072)
      linarith only [hh]
    have hb := rank500_scaled_phi_small ht (a:=12/131072) (by norm_num) (by norm_num)
    rw [hzero j (le_of_not_gt h) hj,Int.cast_zero,zero_div,zero_sub,abs_neg]
    rw [zpow_neg] at hb
    refine hb.trans ?_
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

#print axioms rank500_scaled_phi_small
#print axioms rank500_mass_zero_suffix_short

end Nuttall
