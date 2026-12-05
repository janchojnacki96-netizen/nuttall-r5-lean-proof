import Nuttall.SchurCoarseReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseProbe307To311_checked :
    schurCoarseRangeCheck 307 311 42 = true := by native_decide

#print axioms middleSchurCoarseProbe307To311_checked
end Nuttall
