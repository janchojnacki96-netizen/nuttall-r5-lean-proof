import Nuttall.MiddleSchurFineGroup45To47FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup45To47FastChunkK14To15_checked :
    (List.range' 14 2).all fineGroup45To47FastChunk.fastBand = true := by native_decide

#print axioms fineGroup45To47FastChunkK14To15_checked

end Nuttall
