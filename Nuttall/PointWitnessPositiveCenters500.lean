import Nuttall.PointWitnessPositiveCenterGuard
import Nuttall.PointWitnessRank500DyadicData

namespace Nuttall

private def centerOffsets500Input : String :=
  include_str "../papers/linear-bounds/lean-witness-data/witness-positive-centers-r500-m767.txt"

def witness500PositiveCenterOffsets : Array ℤ :=
  PointWitnessArithmeticData.readPositiveCenterOffsets centerOffsets500Input

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness500PositiveCenterMargins_checked :
    arithmeticWitness500Dyadic.checkPositiveCenterMargins 512 (2^3064) 767
      witness500PositiveCenterOffsets = true := by native_decide

#print axioms witness500PositiveCenterMargins_checked

end Nuttall
