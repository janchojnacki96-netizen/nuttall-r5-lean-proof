import Nuttall.CenteredRankSingleArithmetic

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank19Order19K6Cells114To115_checked :
    CenteredPure.checkSingleChunk 19 19 114 6 114 2 = true := by native_decide

#print axioms centeredRank19Order19K6Cells114To115_checked

end Nuttall
