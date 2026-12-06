import Nuttall.MiddleSchurFineGroup66To68FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup66To68FastChunkK18To18_checked :
    (List.range' 18 1).all fineGroup66To68FastChunk.fastBand = true := by native_decide

#print axioms fineGroup66To68FastChunkK18To18_checked

end Nuttall
