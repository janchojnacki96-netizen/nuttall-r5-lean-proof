import Nuttall.MiddleSchurFineGroup51To53FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup51To53FastChunkK6To7_checked :
    (List.range' 6 2).all fineGroup51To53FastChunk.fastBand = true := by native_decide

#print axioms fineGroup51To53FastChunkK6To7_checked

end Nuttall
