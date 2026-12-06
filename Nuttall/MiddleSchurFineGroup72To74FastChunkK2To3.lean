import Nuttall.MiddleSchurFineGroup72To74FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup72To74FastChunkK2To3_checked :
    (List.range' 2 2).all fineGroup72To74FastChunk.fastBand = true := by native_decide

#print axioms fineGroup72To74FastChunkK2To3_checked

end Nuttall
