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

set_option maxHeartbeats 0 in
private theorem rankElevenGrid_checked : SmallRankCentralGrid.check 11 128 100 7 9 = true := by
  native_decide

/-- The strict signs of Theorem 4.1 at rank eleven and exactly 22 integrations. -/
theorem signRegularWronskians_two_mul_rank_eleven : signRegularWronskians (2*11) 11 :=
  SmallRankCentralGrid.signs_of_checked_grid (r := 11) (H := 128) (Kmax := 7)
    (depth := 9) (by decide) (by decide) (by decide) (by decide)
    unitCutoff_checked rankElevenGrid_checked

/-- The strict signs at level `2*r` through rank eleven, for every `t ≥ 0`. -/
theorem signRegularWronskians_two_mul_of_rank_le_eleven {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 11) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 10
  · exact signRegularWronskians_two_mul_of_rank_le_ten hlo h
  have hr : r = 11 := by omega
  subst r
  exact signRegularWronskians_two_mul_rank_eleven

/-- The bound on the least integration level through rank eleven. -/
theorem kernelIntegrationOrder_le_two_mul_of_rank_le_eleven {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 11) : kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_le_eleven hlo hhi).strictReverseSignRegular.reverseSignRegular

private theorem rankTwelveCutoff_checked : checkScalarCutoffIndex 102 7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rankTwelveGrid_checked : SmallRankCentralGrid.check 12 128 102 7 11 = true := by
  native_decide

/-- The strict signs of Theorem 4.1 at rank twelve and exactly 24 integrations. -/
theorem signRegularWronskians_two_mul_rank_twelve : signRegularWronskians (2*12) 12 :=
  SmallRankCentralGrid.signs_of_checked_grid (r := 12) (H := 128) (Kmax := 7)
    (depth := 11) (by decide) (by decide) (by decide) (by decide)
    rankTwelveCutoff_checked rankTwelveGrid_checked

/-- The strict signs at level `2*r` through rank twelve, for every `t ≥ 0`. -/
theorem signRegularWronskians_two_mul_of_rank_le_twelve {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 12) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 11
  · exact signRegularWronskians_two_mul_of_rank_le_eleven hlo h
  have hr : r = 12 := by omega
  subst r
  exact signRegularWronskians_two_mul_rank_twelve

/-- The bound on the least integration level through rank twelve. -/
theorem kernelIntegrationOrder_le_two_mul_of_rank_le_twelve {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 12) : kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_le_twelve hlo hhi).strictReverseSignRegular.reverseSignRegular

private theorem rankThirteenCutoff_checked : checkScalarCutoffIndex 104 8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem rankThirteenGrid_checked : SmallRankCentralGrid.check 13 128 104 8 13 = true := by
  native_decide

/-- The strict signs of Theorem 4.1 at rank thirteen and exactly 26 integrations. -/
theorem signRegularWronskians_two_mul_rank_thirteen : signRegularWronskians (2*13) 13 :=
  SmallRankCentralGrid.signs_of_checked_grid (r := 13) (H := 128) (Kmax := 8)
    (depth := 13) (by decide) (by decide) (by decide) (by decide)
    rankThirteenCutoff_checked rankThirteenGrid_checked

/-- The strict signs at level `2*r` through rank thirteen, for every `t ≥ 0`. -/
theorem signRegularWronskians_two_mul_of_rank_le_thirteen {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 13) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 12
  · exact signRegularWronskians_two_mul_of_rank_le_twelve hlo h
  have hr : r = 13 := by omega
  subst r
  exact signRegularWronskians_two_mul_rank_thirteen

/-- The bound on the least integration level through rank thirteen. -/
theorem kernelIntegrationOrder_le_two_mul_of_rank_le_thirteen {r : ℕ}
    (hlo : 1 ≤ r) (hhi : r ≤ 13) : kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_le_thirteen hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_rank_thirteen
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_le_thirteen

#print axioms signRegularWronskians_two_mul_rank_twelve
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_le_twelve

#print axioms signRegularWronskians_two_mul_rank_eleven
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_le_eleven

#print axioms signRegularWronskians_two_mul_rank_nine
#print axioms signRegularWronskians_two_mul_rank_ten
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_le_ten

end Nuttall
