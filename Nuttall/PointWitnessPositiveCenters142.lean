import Nuttall.PointWitnessPositiveCenterGuard
import Nuttall.PointWitnessArithmeticCompact

namespace Nuttall

private def centerOffsets142Input : String :=
  include_str "../papers/linear-bounds/lean-witness-data/witness-positive-centers-r142-m196.txt"

private def centerArithmetic142Input : String :=
  include_str "../papers/linear-bounds/lean-witness-data/witness-compact-r142-m196.txt"

/-- This is definitionally the same decoded array as the order-142
residual check, without re-running its expensive certificate here. -/
def centerArithmetic142 : PointWitnessArithmeticData :=
  (PointWitnessArithmeticCompact.decode centerArithmetic142Input).getD ⟨0,0,#[],#[],0,0,0⟩

def witness142PositiveCenterOffsets : Array ℤ :=
  PointWitnessArithmeticData.readPositiveCenterOffsets centerOffsets142Input

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness142PositiveCenterMargins_checked :
    centerArithmetic142.checkPositiveCenterMargins 512 (2^1932) 196
      witness142PositiveCenterOffsets = true := by native_decide

#print axioms witness142PositiveCenterMargins_checked

end Nuttall
