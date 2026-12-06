import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk08_checked :
    (middleParityReplayChunk 8).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk08_checked

end Nuttall
