import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank21Order2CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 21 2 116 10 = true := by native_decide

#print axioms centeredRank21Order2CompleteGrid_checked

end Nuttall
