import Nuttall.MiddleSchurFineGroup42To44FastPrefixClosure
import Nuttall.MiddleSchurFineRank44Band14Candidate

namespace Nuttall

/-- Combine the verified grouped prefix with the independently
replayed final active-knot band for this rank. -/
theorem signRegularWronskians_two_mul_rank_44_band14 :
    signRegularWronskians (2*44) 44 := by
  apply signs_two_mul_42_to_44_of_last_band (by decide) (by decide)
  intro u hu hb hactive hno
  exact fineRank44K14.soundFastBand (by decide) (by decide) (by decide)
    (by decide) (by decide) hu hactive hno fineRank44K14_checked

theorem kernelIntegrationOrder_le_two_mul_rank_44_band14 :
    kernelIntegrationOrder 44 ≤ ((2*44:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signRegularWronskians_two_mul_rank_44_band14.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_44_band14
end Nuttall
