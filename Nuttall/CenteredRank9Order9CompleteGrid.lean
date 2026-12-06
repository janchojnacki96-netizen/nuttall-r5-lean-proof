import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank9Order9CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 9 9 100 7 = true := by native_decide

#print axioms centeredRank9Order9CompleteGrid_checked

end Nuttall
