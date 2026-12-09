import Nuttall.CenteredRankSingleArithmetic

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank19Order19K5Cells104To106_checked :
    CenteredPure.checkSingleChunk 19 19 114 5 104 3 = true := by native_decide

#print axioms centeredRank19Order19K5Cells104To106_checked

end Nuttall
