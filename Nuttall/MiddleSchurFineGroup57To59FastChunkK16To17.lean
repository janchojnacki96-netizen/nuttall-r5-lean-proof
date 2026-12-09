import Nuttall.MiddleSchurFineGroup57To59FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup57To59FastChunkK16To17_checked :
    (List.range' 16 2).all fineGroup57To59FastChunk.fastBand = true := by native_decide

#print axioms fineGroup57To59FastChunkK16To17_checked

end Nuttall
