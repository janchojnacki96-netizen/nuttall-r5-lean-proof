import Nuttall.CenteredRankSharedEnvelopeChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank28Order28SharedBands11To11_checked :
    CenteredPure.checkOrderBandSliceSharedEnvelope 28 28 124 11 1 = true := by native_decide

#print axioms centeredRank28Order28SharedBands11To11_checked

end Nuttall
