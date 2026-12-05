import Nuttall.MiddleSchurCoarseMediumData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseMedium3_checked :
    middleSchurCoarseMedium3.all MiddleSchurCoarseRow.check = true := by native_decide

#print axioms middleSchurCoarseMedium3_checked

end Nuttall
