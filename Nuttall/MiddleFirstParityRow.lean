import Nuttall.MiddleParityRowData

namespace Nuttall

/-- Numerically the tightest positive-deficit block. Checking it first
exercises all five deficit classes and the logarithmic quarter selection. -/
def firstMiddleParityRow : MiddleParityRow := ⟨33,34,129,13,1⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem firstMiddleParityRow_checked : firstMiddleParityRow.check = true := by
  native_decide

#print axioms firstMiddleParityRow_checked

end Nuttall
