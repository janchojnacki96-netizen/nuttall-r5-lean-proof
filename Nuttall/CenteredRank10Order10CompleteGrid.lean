import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank10Order10CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 10 10 100 7 = true := by native_decide

#print axioms centeredRank10Order10CompleteGrid_checked

end Nuttall
