import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk21_checked :
    (middleParityReplayChunk 21).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk21_checked

end Nuttall
