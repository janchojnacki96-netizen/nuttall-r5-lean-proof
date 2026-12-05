import Nuttall.MiddleSchurFineGroup66To68FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup66To68FastChunkK12To13_checked :
    (List.range' 12 2).all fineGroup66To68FastChunk.fastBand = true := by native_decide

#print axioms fineGroup66To68FastChunkK12To13_checked

end Nuttall
