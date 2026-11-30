import Nuttall.SmallRankCentralGrid
import Nuttall.TwoMulSmallRank

namespace Nuttall

private theorem unitCutoff_checked : checkScalarCutoffIndex 100 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rankNineGrid_checked : SmallRankCentralGrid.check 9 128 100 7 5 = true := by
  native_decide

set_option maxHeartbeats 0 in
private theorem rankTenGrid_checked : SmallRankCentralGrid.check 10 128 100 7 7 = true := by
  native_decide

/-- The strict signs of Theorem 4.1 at rank nine and exactly 18 integrations. -/
theorem signRegularWronskians_two_mul_rank_nine : signRegularWronskians (2*9) 9 :=
  SmallRankCentralGrid.signs_of_checked_grid (r := 9) (H := 128) (Kmax := 7)
    (depth := 5) (by decide) (by decide) (by decide) (by decide)
    unitCutoff_checked rankNineGrid_checked

/-- The strict signs at level `2*r` through rank nine, for every `t ≥ 0`. -/
theorem signRegularWronskians_two_mul_of_rank_le_nine {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 9) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 8
  · exact signRegularWronskians_two_mul_of_rank_le_eight hlo h
  have hr : r = 9 := by omega
  subst r
  exact signRegularWronskians_two_mul_rank_nine

/-- The bound on the least integration level through rank nine. -/
theorem kernelIntegrationOrder_le_two_mul_of_rank_le_nine {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 9) : kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_le_nine hlo hhi).strictReverseSignRegular.reverseSignRegular

/-- The strict signs of Theorem 4.1 at rank ten and exactly 20 integrations. -/
theorem signRegularWronskians_two_mul_rank_ten : signRegularWronskians (2*10) 10 :=
  SmallRankCentralGrid.signs_of_checked_grid (r := 10) (H := 128) (Kmax := 7)
    (depth := 7) (by decide) (by decide) (by decide) (by decide)
    unitCutoff_checked rankTenGrid_checked

/-- The strict signs at level `2*r` through rank ten, for every `t ≥ 0`. -/
theorem signRegularWronskians_two_mul_of_rank_le_ten {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 10) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 9
  · exact signRegularWronskians_two_mul_of_rank_le_nine hlo h
  have hr : r = 10 := by omega
  subst r
  exact signRegularWronskians_two_mul_rank_ten

/-- The bound on the least integration level through rank ten. -/
theorem kernelIntegrationOrder_le_two_mul_of_rank_le_ten {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 10) : kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_le_ten hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_rank_nine
#print axioms signRegularWronskians_two_mul_rank_ten
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_le_ten

end Nuttall
