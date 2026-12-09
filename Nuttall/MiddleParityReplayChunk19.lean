import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk19_checked :
    (middleParityReplayChunk 19).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk19_checked

end Nuttall
