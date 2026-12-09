import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank22Order13CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 22 13 117 10 = true := by native_decide

#print axioms centeredRank22Order13CompleteGrid_checked

end Nuttall
