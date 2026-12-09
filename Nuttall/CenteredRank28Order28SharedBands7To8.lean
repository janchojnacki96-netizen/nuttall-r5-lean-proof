import Nuttall.CenteredRankSharedEnvelopeChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank28Order28SharedBands7To8_checked :
    CenteredPure.checkOrderBandSliceSharedEnvelope 28 28 124 7 2 = true := by native_decide

#print axioms centeredRank28Order28SharedBands7To8_checked

end Nuttall
