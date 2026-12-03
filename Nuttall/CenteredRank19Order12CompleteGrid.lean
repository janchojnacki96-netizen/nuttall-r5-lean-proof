import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank19Order12CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 19 12 114 9 = true := by native_decide

#print axioms centeredRank19Order12CompleteGrid_checked

end Nuttall
