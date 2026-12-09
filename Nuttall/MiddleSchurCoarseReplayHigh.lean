import Nuttall.SchurCoarseReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem schurCoarse_568_589_checked : schurCoarseRangeCheck 568 589 59 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem schurCoarse_590_611_checked : schurCoarseRangeCheck 590 611 60 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem schurCoarse_612_635_checked : schurCoarseRangeCheck 612 635 61 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem schurCoarse_636_649_checked : schurCoarseRangeCheck 636 649 62 = true := by native_decide

#print axioms schurCoarse_568_589_checked
#print axioms schurCoarse_590_611_checked
#print axioms schurCoarse_612_635_checked
#print axioms schurCoarse_636_649_checked

end Nuttall
