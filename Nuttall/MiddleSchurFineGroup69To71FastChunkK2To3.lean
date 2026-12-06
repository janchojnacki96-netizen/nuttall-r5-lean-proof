import Nuttall.MiddleSchurFineGroup69To71FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup69To71FastChunkK2To3_checked :
    (List.range' 2 2).all fineGroup69To71FastChunk.fastBand = true := by native_decide

#print axioms fineGroup69To71FastChunkK2To3_checked

end Nuttall
