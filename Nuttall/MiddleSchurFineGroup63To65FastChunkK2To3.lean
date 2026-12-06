import Nuttall.MiddleSchurFineGroup63To65FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup63To65FastChunkK2To3_checked :
    (List.range' 2 2).all fineGroup63To65FastChunk.fastBand = true := by native_decide

#print axioms fineGroup63To65FastChunkK2To3_checked

end Nuttall
