import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank23Order16CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 23 16 119 10 = true := by native_decide

#print axioms centeredRank23Order16CompleteGrid_checked

end Nuttall
