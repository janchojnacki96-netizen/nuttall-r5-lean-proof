import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk02_checked :
    (middleParityReplayChunk 2).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk02_checked

end Nuttall
