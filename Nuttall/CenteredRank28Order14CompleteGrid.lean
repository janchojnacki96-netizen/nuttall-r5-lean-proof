import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank28Order14CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 28 14 124 11 = true := by native_decide

theorem centeredRank28Order14CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 28 14 124 11 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank28Order14CompleteGrid_checked_envelope

#print axioms centeredRank28Order14CompleteGrid_checked

end Nuttall
