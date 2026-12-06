import Nuttall.WitnessFourierDyadicBudget
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private paperPositiveWitnessRadius_le from Nuttall.WitnessFourierDyadicBudget

/-- On the independent replay path, a one-bit stronger rounding
allowance leaves room for the archive-vs-replay discrepancy. -/
theorem witness142_replay_radius_le :
    paperPositiveWitnessRadius 832 (Real.pi*32768/24) (-4782) ≤ (2:ℝ)^(-3581:ℤ) := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  have H := paperPositiveWitnessRadius_le (A:=832) (B:=Real.pi*32768/24) 1200 (-4782)
    (by norm_num; linarith only [h])
    (by norm_num; linarith only [h',hp])
    (by norm_num; linarith only [h'])
  exact H

theorem witness500_replay_radius_le :
    paperPositiveWitnessRadius 1600 (Real.pi*131072/48) (-8758) ≤ (2:ℝ)^(-6449:ℤ) := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  have H := paperPositiveWitnessRadius_le (A:=1600) (B:=Real.pi*131072/48) 2308 (-8758)
    (by norm_num; linarith only [h])
    (by norm_num; linarith only [h',hp])
    (by norm_num; linarith only [h'])
  exact H

/-- After rescaling, the certified analytic radius uses at most
half the available margin; the compressed signed drift fits the rest. -/
theorem witness_replay_scaled_headroom {p : ℕ} (h : 576 ≤ p) :
    (2:ℝ)^p+(2:ℝ)^576 ≤ (2:ℝ)^(p+1) := by
  have H : (2:ℝ)^576 ≤ (2:ℝ)^p :=
    pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ (2:ℝ) p, mul_two]
  exact add_le_add le_rfl H

#print axioms witness142_replay_radius_le
#print axioms witness500_replay_radius_le
#print axioms witness_replay_scaled_headroom

end Nuttall
