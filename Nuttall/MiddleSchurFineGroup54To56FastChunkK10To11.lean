import Nuttall.MiddleSchurFineGroup54To56FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup54To56FastChunkK10To11_checked :
    (List.range' 10 2).all fineGroup54To56FastChunk.fastBand = true := by native_decide

#print axioms fineGroup54To56FastChunkK10To11_checked

end Nuttall
