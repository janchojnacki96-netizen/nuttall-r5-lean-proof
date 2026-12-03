import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank30Order1CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 30 1 125 12 = true := by native_decide

theorem centeredRank30Order1CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 30 1 125 12 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank30Order1CompleteGrid_checked_envelope

#print axioms centeredRank30Order1CompleteGrid_checked

end Nuttall
