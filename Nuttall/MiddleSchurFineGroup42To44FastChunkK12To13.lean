import Nuttall.MiddleSchurFineGroup42To44FastChunkData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineGroup42To44FastChunkK12To13_checked :
    (List.range' 12 2).all fineGroup42To44FastChunk.fastBand = true := by native_decide

#print axioms fineGroup42To44FastChunkK12To13_checked

end Nuttall
