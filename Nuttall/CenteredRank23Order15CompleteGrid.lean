import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank23Order15CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 23 15 119 10 = true := by native_decide

#print axioms centeredRank23Order15CompleteGrid_checked

end Nuttall
