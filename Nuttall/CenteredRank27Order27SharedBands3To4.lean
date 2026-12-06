import Nuttall.CenteredRankSharedEnvelopeChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank27Order27SharedBands3To4_checked :
    CenteredPure.checkOrderBandSliceSharedEnvelope 27 27 123 3 2 = true := by native_decide

#print axioms centeredRank27Order27SharedBands3To4_checked

end Nuttall
