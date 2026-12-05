import Nuttall.MiddleSchurFineGroup42To44FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup42To44FastChunkK10To11_checked :
    (List.range' 10 2).all fineGroup42To44FastChunk.fastBand = true := by native_decide

#print axioms fineGroup42To44FastChunkK10To11_checked

end Nuttall
