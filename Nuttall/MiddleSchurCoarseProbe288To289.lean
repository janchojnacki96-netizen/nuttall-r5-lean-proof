import Nuttall.SchurCoarseReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseProbe288To289_checked :
    schurCoarseRangeCheck 288 289 40 = true := by native_decide

#print axioms middleSchurCoarseProbe288To289_checked
end Nuttall
