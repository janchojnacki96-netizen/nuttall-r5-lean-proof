import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk15_checked :
    (middleParityReplayChunk 15).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk15_checked

end Nuttall
