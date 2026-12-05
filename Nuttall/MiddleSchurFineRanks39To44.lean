import Nuttall.MiddleSchurFineGroup39To41FastChunkClosure
import Nuttall.MiddleSchurFineRank42Band14Closure
import Nuttall.MiddleSchurFineRank43Band14Closure
import Nuttall.MiddleSchurFineRank44Band14Closure
import Mathlib.Tactic.IntervalCases

namespace Nuttall

/-- All six ranks use the strict whole-axis criterion; ranks 42–44
share a verified prefix but use independent final-band certificates. -/
theorem signRegularWronskians_two_mul_of_rank_39_to_44 {r : ℕ}
    (hlo : 39 ≤ r) (hhi : r ≤ 44) : signRegularWronskians (2*r) r := by
  by_cases h : r ≤ 41
  · exact signRegularWronskians_two_mul_of_rank_39_to_41_chunked hlo h
  · have hl : 42 ≤ r := by omega
    interval_cases r
    · exact signRegularWronskians_two_mul_rank_42_band14
    · exact signRegularWronskians_two_mul_rank_43_band14
    · exact signRegularWronskians_two_mul_rank_44_band14

theorem kernelIntegrationOrder_le_two_mul_of_rank_39_to_44 {r : ℕ}
    (hlo : 39 ≤ r) (hhi : r ≤ 44) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_39_to_44 hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_39_to_44
end Nuttall
