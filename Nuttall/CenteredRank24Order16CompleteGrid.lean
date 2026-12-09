import Nuttall.CenteredRankOrderReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank24Order16CompleteGrid_checked :
    CenteredPure.checkOrderGridHorner 24 16 120 11 = true := by native_decide

#print axioms centeredRank24Order16CompleteGrid_checked

end Nuttall
