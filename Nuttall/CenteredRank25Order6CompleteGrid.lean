import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank25Order6CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 25 6 121 11 = true := by native_decide

#print axioms centeredRank25Order6CompleteGrid_checked

end Nuttall
