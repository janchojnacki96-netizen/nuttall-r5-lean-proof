import Nuttall.MomentSchurPhaseLogConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

namespace Nuttall

noncomputable def phaseT : ℝ := 3000000000000
noncomputable def phaseU : ℝ := 32400000000
noncomputable def phaseL : ℝ := Real.log phaseT

private theorem phaseL_lo : (28.72963:ℝ) ≤ phaseL := phase_log_T_bounds.1.le
private theorem phaseL_hi : phaseL ≤ (28.72964:ℝ) := phase_log_T_bounds.2.le
private theorem phaseL_pos : 0 < phaseL := lt_of_lt_of_le (by norm_num) phaseL_lo
private theorem phaseT_pos : 0 < phaseT := by norm_num [phaseT]

/-- Algebraic certificate for a rational power; no approximation of
a non-integer power occurs in the numeric side of the proof. -/
private theorem phase_rpow_le_of_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a b : ℕ) (hb : b ≠ 0) (h : x^a ≤ y^b) :
    x ^ ((a:ℝ)/(b:ℝ)) ≤ y := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy hb).mp
  rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ hb', Real.rpow_natCast]
  exact h

private theorem phaseL_pow₁ : phaseL ^ (33/10:ℝ) ≤ 64937 := by
  calc
    _ ≤ (28.72964:ℝ) ^ (33/10:ℝ) := Real.rpow_le_rpow phaseL_pos.le phaseL_hi (by norm_num)
    _ ≤ _ := phase_rpow_le_of_pow_le (by norm_num) (by norm_num) 33 10
      (by decide) (by norm_num)

private theorem phaseL_pow₂ : phaseL ^ (16/5:ℝ) ≤ 46415 := by
  calc
    _ ≤ (28.72964:ℝ) ^ (16/5:ℝ) := Real.rpow_le_rpow phaseL_pos.le phaseL_hi (by norm_num)
    _ ≤ _ := phase_rpow_le_of_pow_le (by norm_num) (by norm_num) 16 5
      (by decide) (by norm_num)

private theorem phaseT_pow₁ : phaseT ^ (2/5:ℝ) ≤ 97915 :=
  phase_rpow_le_of_pow_le phaseT_pos.le (by norm_num) 2 5 (by decide) (by norm_num [phaseT])

private theorem phaseT_pow₂ : phaseT ^ (4/15:ℝ) ≤ (2124.39:ℝ) :=
  phase_rpow_le_of_pow_le phaseT_pos.le (by norm_num) 4 15 (by decide) (by norm_num [phaseT])

/-- The upper expression for the unweighted tail, multiplied by T^k. -/
noncomputable def phaseAllScaled (k : ℝ) : ℝ :=
  phaseT*(Real.log (phaseT/(2*Real.pi))+1/(k-1))/(2*Real.pi*(k-1))+(4*phaseL+2/k)

/-- The upper expression for a density-count tail, multiplied by T^k. -/
noncomputable def phaseDensityScaled (k a b c d : ℝ) : ℝ :=
  2*k*(c*phaseL^b*phaseT^a/(k-a-b/phaseL)+d*phaseL^2/(k-2/phaseL))

private noncomputable def phaseAllScaledBox (k : ℝ) : ℝ :=
  phaseT*(26.8918+1/(k-1))/(2*3.14159265358979323846*(k-1))+(4*28.72964+2/k)

private noncomputable def phaseDensityScaledBox (k a b c d u v : ℝ) : ℝ :=
  2*k*(c*u*v/(k-a-b/28.72963)+d*28.72964^2/(k-2/28.72963))

private theorem phase_all_scaled_le (k : ℝ) (hk : 1 < k) :
    phaseAllScaled k ≤ phaseAllScaledBox k := by
  unfold phaseAllScaled phaseAllScaledBox
  have hk' : 0 < k-1 := sub_pos.mpr hk
  have hpi : (3.14159265358979323846:ℝ) ≤ Real.pi := Real.pi_gt_d20.le
  have hn : Real.log (phaseT/(2*Real.pi))+1/(k-1) ≤ 26.8918+1/(k-1) :=
    add_le_add phase_log_T_div_two_pi_lt.le le_rfl
  have hp : 0 ≤ phaseT*(26.8918+1/(k-1)) :=
    mul_nonneg phaseT_pos.le (add_nonneg (by norm_num) (one_div_nonneg.mpr hk'.le))
  apply add_le_add
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn phaseT_pos.le)
      (by positivity : 0 ≤ 2*Real.pi*(k-1))).trans ?_
    exact div_le_div_of_nonneg_left hp (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi (by norm_num)) hk'.le)
  · exact add_le_add (mul_le_mul_of_nonneg_left phaseL_hi (by norm_num)) le_rfl

private theorem phase_density_scaled_le (k a b c d u v : ℝ)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : phaseL^b ≤ u) (hv : phaseT^a ≤ v)
    (h₁ : 0 < k-a-b/28.72963) (h₂ : 0 < k-2/28.72963) :
    phaseDensityScaled k a b c d ≤ phaseDensityScaledBox k a b c d u v := by
  unfold phaseDensityScaled phaseDensityScaledBox
  have hd₁ : k-a-b/28.72963 ≤ k-a-b/phaseL :=
    sub_le_sub_left (div_le_div_of_nonneg_left hb (by norm_num) phaseL_lo) _
  have hd₂ : k-2/28.72963 ≤ k-2/phaseL :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) phaseL_lo) _
  have hL : 0 ≤ phaseL^b := Real.rpow_nonneg phaseL_pos.le _
  have hT : 0 ≤ phaseT^a := Real.rpow_nonneg phaseT_pos.le _
  have hn₁ : c*phaseL^b*phaseT^a ≤ c*u*v :=
    mul_le_mul (mul_le_mul_of_nonneg_left hu hc) hv hT (mul_nonneg hc (hL.trans hu))
  have hn₂ : d*phaseL^2 ≤ d*28.72964^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ phaseL_pos.le phaseL_hi 2) hd
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact div_le_div₀ (mul_nonneg (mul_nonneg hc (hL.trans hu)) (hT.trans hv)) hn₁ h₁ hd₁
  · exact div_le_div₀ (mul_nonneg hd (sq_nonneg _)) hn₂ h₂ hd₂

/-- The manuscript's weighted upper expression, multiplied by T^k.
This definition concerns scalar estimates, not actual zero counts. -/
noncomputable def phaseWeightedScaled (k : ℝ) : ℝ :=
  0.49*phaseAllScaled k +
    0.15*phaseDensityScaled k (2/5) (33/10) 8.98 3.59 +
    0.36*phaseDensityScaled k (4/15) (16/5) 11.50 3.19

private noncomputable def phaseWeightedScaledBox (k : ℝ) : ℝ :=
  0.49*phaseAllScaledBox k +
    0.15*phaseDensityScaledBox k (2/5) (33/10) 8.98 3.59 64937 97915 +
    0.36*phaseDensityScaledBox k (4/15) (16/5) 11.50 3.19 46415 2124.39

private theorem phase_weighted_scaled_le (k : ℝ) (hk : 4 ≤ k) :
    phaseWeightedScaled k ≤ phaseWeightedScaledBox k := by
  have h1 : 1 < k := lt_of_lt_of_le (by norm_num) hk
  have h0 : 0 ≤ k := le_trans (by norm_num : (0:ℝ) ≤ 4) hk
  have hA := phase_all_scaled_le k h1
  have hB := phase_density_scaled_le k (2/5) (33/10) 8.98 3.59 64937 97915
    h0 (by norm_num) (by norm_num) (by norm_num) phaseL_pow₁ phaseT_pow₁
    (lt_of_lt_of_le (show (0:ℝ)<4-2/5-(33/10)/28.72963 by norm_num) (by linarith only [hk])) (lt_of_lt_of_le (show (0:ℝ)<4-2/28.72963 by norm_num) (by linarith only [hk]))
  have hC := phase_density_scaled_le k (4/15) (16/5) 11.50 3.19 46415 2124.39
    h0 (by norm_num) (by norm_num) (by norm_num) phaseL_pow₂ phaseT_pow₂
    (lt_of_lt_of_le (show (0:ℝ)<4-4/15-(16/5)/28.72963 by norm_num) (by linarith only [hk])) (lt_of_lt_of_le (show (0:ℝ)<4-2/28.72963 by norm_num) (by linarith only [hk]))
  unfold phaseWeightedScaled phaseWeightedScaledBox
  linarith only [hA,hB,hC]

theorem phase_weighted_four_bound :
    phaseWeightedScaled 4 / phaseT^4 < (2.64660:ℝ) / 10^38 := by
  refine (div_le_div_of_nonneg_right (phase_weighted_scaled_le 4 le_rfl)
    (pow_nonneg phaseT_pos.le 4)).trans_lt ?_
  norm_num [phaseWeightedScaledBox,phaseAllScaledBox,phaseDensityScaledBox,phaseT]

theorem phase_weighted_six_bound :
    phaseWeightedScaled 6 / phaseT^6 < (1.76582:ℝ) / 10^63 := by
  refine (div_le_div_of_nonneg_right (phase_weighted_scaled_le 6 (by norm_num))
    (pow_nonneg phaseT_pos.le 6)).trans_lt ?_
  norm_num [phaseWeightedScaledBox,phaseAllScaledBox,phaseDensityScaledBox,phaseT]

#print axioms phase_weighted_four_bound
#print axioms phase_weighted_six_bound

end Nuttall
