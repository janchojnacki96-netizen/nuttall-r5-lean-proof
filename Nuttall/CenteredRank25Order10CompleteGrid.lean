import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank25Order10CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 25 10 121 11 = true := by native_decide

#print axioms centeredRank25Order10CompleteGrid_checked

end Nuttall
