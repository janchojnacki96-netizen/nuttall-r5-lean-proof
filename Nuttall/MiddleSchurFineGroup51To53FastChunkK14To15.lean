import Nuttall.MiddleSchurFineGroup51To53FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup51To53FastChunkK14To15_checked :
    (List.range' 14 2).all fineGroup51To53FastChunk.fastBand = true := by native_decide

#print axioms fineGroup51To53FastChunkK14To15_checked

end Nuttall
