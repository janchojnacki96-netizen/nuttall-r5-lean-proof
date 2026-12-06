import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank27Order22CompleteGrid_checked_envelope :
    CenteredPure.checkOrderGridSharedEnvelope 27 22 123 11 = true := by native_decide

theorem centeredRank27Order22CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 27 22 123 11 = true := by
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact centeredRank27Order22CompleteGrid_checked_envelope

#print axioms centeredRank27Order22CompleteGrid_checked

end Nuttall
