import Nuttall.CenteredRankSingleArithmetic

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank19Order17K5Cells103To105_checked :
    CenteredPure.checkSingleChunk 19 17 114 5 103 3 = true := by native_decide

#print axioms centeredRank19Order17K5Cells103To105_checked

end Nuttall
