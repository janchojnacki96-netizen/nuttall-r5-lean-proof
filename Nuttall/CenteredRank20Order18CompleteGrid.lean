import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank20Order18CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 20 18 115 9 = true := by native_decide

#print axioms centeredRank20Order18CompleteGrid_checked

end Nuttall
