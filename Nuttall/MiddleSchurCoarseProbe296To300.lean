import Nuttall.SchurCoarseReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseProbe296To300_checked :
    schurCoarseRangeCheck 296 300 41 = true := by native_decide

#print axioms middleSchurCoarseProbe296To300_checked
end Nuttall
