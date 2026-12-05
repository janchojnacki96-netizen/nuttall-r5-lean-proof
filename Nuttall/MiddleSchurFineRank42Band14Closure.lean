import Nuttall.MiddleSchurFineGroup42To44FastPrefixClosure
import Nuttall.MiddleSchurFineRank42Band14Candidate

namespace Nuttall

/-- Combine the verified grouped prefix with the independently
replayed final active-knot band for this rank. -/
theorem signRegularWronskians_two_mul_rank_42_band14 :
    signRegularWronskians (2*42) 42 := by
  apply signs_two_mul_42_to_44_of_last_band (by decide) (by decide)
  intro u hu hb hactive hno
  exact fineRank42K14.soundFastBand (by decide) (by decide) (by decide)
    (by decide) (by decide) hu hactive hno fineRank42K14_checked

theorem kernelIntegrationOrder_le_two_mul_rank_42_band14 :
    kernelIntegrationOrder 42 ≤ ((2*42:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signRegularWronskians_two_mul_rank_42_band14.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_42_band14
end Nuttall
