import Nuttall.MiddleSchurFineGroup57To59FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup57To59FastChunkK8To9_checked :
    (List.range' 8 2).all fineGroup57To59FastChunk.fastBand = true := by native_decide

#print axioms fineGroup57To59FastChunkK8To9_checked

end Nuttall
