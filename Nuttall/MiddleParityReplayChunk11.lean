import Nuttall.MiddleParityReplayChunks

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleParityReplayChunk11_checked :
    (middleParityReplayChunk 11).all MiddleParityRow.check = true := by
  native_decide

#print axioms middleParityReplayChunk11_checked

end Nuttall
