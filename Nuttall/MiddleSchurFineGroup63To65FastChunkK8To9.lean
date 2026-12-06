import Nuttall.MiddleSchurFineGroup63To65FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup63To65FastChunkK8To9_checked :
    (List.range' 8 2).all fineGroup63To65FastChunk.fastBand = true := by native_decide

#print axioms fineGroup63To65FastChunkK8To9_checked

end Nuttall
