import Nuttall.SchurCoarseReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseProbe304To306_checked :
    schurCoarseRangeCheck 304 306 42 = true := by native_decide

#print axioms middleSchurCoarseProbe304To306_checked
end Nuttall
