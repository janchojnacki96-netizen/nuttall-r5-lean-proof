import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk07_checked :
    (middleParityReplayChunk 7).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk07_checked

end Nuttall
