import Nuttall.MiddleSchurFineGroup60To62FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup60To62FastChunkK8To9_checked :
    (List.range' 8 2).all fineGroup60To62FastChunk.fastBand = true := by native_decide

#print axioms fineGroup60To62FastChunkK8To9_checked

end Nuttall
