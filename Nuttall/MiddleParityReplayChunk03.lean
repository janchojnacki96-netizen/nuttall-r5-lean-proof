import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk03_checked :
    (middleParityReplayChunk 3).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk03_checked

end Nuttall
