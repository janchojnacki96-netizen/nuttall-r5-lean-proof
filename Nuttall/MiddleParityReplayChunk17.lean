import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk17_checked :
    (middleParityReplayChunk 17).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk17_checked

end Nuttall
