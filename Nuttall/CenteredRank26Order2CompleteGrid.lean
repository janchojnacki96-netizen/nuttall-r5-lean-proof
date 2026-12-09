import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank26Order2CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 26 2 122 11 = true := by native_decide

theorem centeredRank26Order2CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 26 2 122 11 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank26Order2CompleteGrid_checked_envelope

#print axioms centeredRank26Order2CompleteGrid_checked

end Nuttall
