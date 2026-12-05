import Nuttall.MiddleSchurCoarseMediumData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseMedium1_checked :
    middleSchurCoarseMedium1.all MiddleSchurCoarseRow.check = true := by native_decide

#print axioms middleSchurCoarseMedium1_checked

end Nuttall
