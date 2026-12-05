import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank20Order5CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 20 5 115 9 = true := by native_decide

#print axioms centeredRank20Order5CompleteGrid_checked

end Nuttall
