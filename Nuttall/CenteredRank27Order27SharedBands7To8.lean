import Nuttall.CenteredRankSharedEnvelopeChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank27Order27SharedBands7To8_checked :
    CenteredPure.checkOrderBandSliceSharedEnvelope 27 27 123 7 2 = true := by native_decide

#print axioms centeredRank27Order27SharedBands7To8_checked

end Nuttall
