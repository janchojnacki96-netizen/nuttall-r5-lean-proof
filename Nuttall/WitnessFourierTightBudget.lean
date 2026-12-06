import Nuttall.WitnessFourierDyadicBudget
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private paperPositiveWitnessRadius_le from Nuttall.WitnessFourierDyadicBudget

/-- Sufficient positive-index error target for the archived rank-142
residual guard. The proof assumes a stronger fixed-point analysis
(one extra bit) than the printed conservative allowance. -/
theorem tighterPositiveWitnessRadius_rank142_le :
    paperPositiveWitnessRadius 832 (Real.pi*32768/24) (-4781) ≤ (2:ℝ)^(-3580:ℤ) := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  have H := paperPositiveWitnessRadius_le (A:=832) (B:=Real.pi*32768/24) 1200 (-4781)
    (by norm_num; linarith only [h])
    (by norm_num; linarith only [h',hp])
    (by norm_num; linarith only [h'])
  exact H

/-- Sufficient positive-index error target for the archived rank-500
residual guard, with no assertion about the actual computed centers. -/
theorem tighterPositiveWitnessRadius_rank500_le :
    paperPositiveWitnessRadius 1600 (Real.pi*131072/48) (-8757) ≤ (2:ℝ)^(-6448:ℤ) := by
  have h := Real.log_two_gt_d9
  have h' := Real.log_two_lt_d9
  have hp := Real.pi_gt_three
  have H := paperPositiveWitnessRadius_le (A:=1600) (B:=Real.pi*131072/48) 2308 (-8757)
    (by norm_num; linarith only [h])
    (by norm_num; linarith only [h',hp])
    (by norm_num; linarith only [h'])
  exact H

#print axioms tighterPositiveWitnessRadius_rank142_le
#print axioms tighterPositiveWitnessRadius_rank500_le

end Nuttall
