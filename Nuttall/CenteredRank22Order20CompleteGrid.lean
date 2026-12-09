import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank22Order20CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 22 20 117 10 = true := by native_decide

#print axioms centeredRank22Order20CompleteGrid_checked

end Nuttall
