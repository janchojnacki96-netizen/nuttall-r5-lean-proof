import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank22Order15CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 22 15 117 10 = true := by native_decide

#print axioms centeredRank22Order15CompleteGrid_checked

end Nuttall
