import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk18_checked :
    (middleParityReplayChunk 18).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk18_checked

end Nuttall
