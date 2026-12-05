import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk06_checked :
    (middleParityReplayChunk 6).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk06_checked

end Nuttall
