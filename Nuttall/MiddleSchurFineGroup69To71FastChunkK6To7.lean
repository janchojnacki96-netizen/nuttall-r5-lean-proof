import Nuttall.MiddleSchurFineGroup69To71FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup69To71FastChunkK6To7_checked :
    (List.range' 6 2).all fineGroup69To71FastChunk.fastBand = true := by native_decide

#print axioms fineGroup69To71FastChunkK6To7_checked

end Nuttall
