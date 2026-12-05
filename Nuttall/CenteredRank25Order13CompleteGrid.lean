import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank25Order13CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 25 13 121 11 = true := by native_decide

theorem centeredRank25Order13CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 25 13 121 11 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank25Order13CompleteGrid_checked_envelope

#print axioms centeredRank25Order13CompleteGrid_checked

end Nuttall
