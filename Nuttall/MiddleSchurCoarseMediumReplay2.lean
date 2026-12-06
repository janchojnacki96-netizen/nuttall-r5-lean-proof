import Nuttall.MiddleSchurCoarseMediumData

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurCoarseMedium2_checked :
    middleSchurCoarseMedium2.all MiddleSchurCoarseRow.check = true := by native_decide

#print axioms middleSchurCoarseMedium2_checked

end Nuttall
