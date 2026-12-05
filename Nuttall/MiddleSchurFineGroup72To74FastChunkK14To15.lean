import Nuttall.MiddleSchurFineGroup72To74FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup72To74FastChunkK14To15_checked :
    (List.range' 14 2).all fineGroup72To74FastChunk.fastBand = true := by native_decide

#print axioms fineGroup72To74FastChunkK14To15_checked

end Nuttall
