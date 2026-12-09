import Nuttall.MiddleSchurFineGroup39To41FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup39To41FastChunkK12To13_checked :
    (List.range' 12 2).all fineGroup39To41FastChunk.fastBand = true := by native_decide

#print axioms fineGroup39To41FastChunkK12To13_checked

end Nuttall
