import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk16_checked :
    (middleParityReplayChunk 16).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk16_checked

end Nuttall
