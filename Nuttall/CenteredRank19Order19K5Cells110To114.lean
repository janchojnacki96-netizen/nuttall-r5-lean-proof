import Nuttall.CenteredRankSingleArithmetic

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank19Order19K5Cells110To114_checked :
    CenteredPure.checkSingleChunk 19 19 114 5 110 5 = true := by native_decide

#print axioms centeredRank19Order19K5Cells110To114_checked

end Nuttall
