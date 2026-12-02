import Nuttall.MiddleSchurCoarseMediumData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseMedium0_checked :
    middleSchurCoarseMedium0.all MiddleSchurCoarseRow.check = true := by native_decide

#print axioms middleSchurCoarseMedium0_checked

end Nuttall
