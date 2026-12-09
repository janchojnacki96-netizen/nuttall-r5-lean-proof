import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank25Order15CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 25 15 121 11 = true := by native_decide

theorem centeredRank25Order15CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 25 15 121 11 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank25Order15CompleteGrid_checked_envelope

#print axioms centeredRank25Order15CompleteGrid_checked

end Nuttall
