import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank29Order1CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 29 1 124 11 = true := by native_decide

theorem centeredRank29Order1CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 29 1 124 11 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank29Order1CompleteGrid_checked_envelope

#print axioms centeredRank29Order1CompleteGrid_checked

end Nuttall
