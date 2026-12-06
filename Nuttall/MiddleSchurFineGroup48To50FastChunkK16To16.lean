import Nuttall.MiddleSchurFineGroup48To50FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup48To50FastChunkK16To16_checked :
    (List.range' 16 1).all fineGroup48To50FastChunk.fastBand = true := by native_decide

#print axioms fineGroup48To50FastChunkK16To16_checked

end Nuttall
