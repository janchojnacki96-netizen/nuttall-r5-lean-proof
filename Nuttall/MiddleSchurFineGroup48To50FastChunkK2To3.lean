import Nuttall.MiddleSchurFineGroup48To50FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup48To50FastChunkK2To3_checked :
    (List.range' 2 2).all fineGroup48To50FastChunk.fastBand = true := by native_decide

#print axioms fineGroup48To50FastChunkK2To3_checked

end Nuttall
