import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk14_checked :
    (middleParityReplayChunk 14).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk14_checked

end Nuttall
