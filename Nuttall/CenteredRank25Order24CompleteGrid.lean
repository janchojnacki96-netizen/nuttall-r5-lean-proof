import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank25Order24CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 25 24 121 11 = true := by native_decide

theorem centeredRank25Order24CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 25 24 121 11 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank25Order24CompleteGrid_checked_envelope

#print axioms centeredRank25Order24CompleteGrid_checked

end Nuttall
