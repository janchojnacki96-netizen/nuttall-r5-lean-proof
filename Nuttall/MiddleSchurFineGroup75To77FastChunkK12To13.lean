import Nuttall.MiddleSchurFineGroup75To77FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup75To77FastChunkK12To13_checked :
    (List.range' 12 2).all fineGroup75To77FastChunk.fastBand = true := by native_decide

#print axioms fineGroup75To77FastChunkK12To13_checked

end Nuttall
