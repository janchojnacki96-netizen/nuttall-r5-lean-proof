import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk20_checked :
    (middleParityReplayChunk 20).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk20_checked

end Nuttall
