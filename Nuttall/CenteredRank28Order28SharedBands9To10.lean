import Nuttall.CenteredRankSharedEnvelopeChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank28Order28SharedBands9To10_checked :
    CenteredPure.checkOrderBandSliceSharedEnvelope 28 28 124 9 2 = true := by native_decide

#print axioms centeredRank28Order28SharedBands9To10_checked

end Nuttall
