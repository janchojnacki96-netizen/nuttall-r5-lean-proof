import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk13_checked :
    (middleParityReplayChunk 13).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk13_checked

end Nuttall
