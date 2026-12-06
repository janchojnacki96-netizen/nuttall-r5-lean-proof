import Nuttall.PointWitnessRank500DyadicData
import Nuttall.PointWitnessDyadicRows

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem arithmeticWitness500_dyadicGuard :
    arithmeticWitness500Dyadic.dimension = 500 ∧
      arithmeticWitness500Dyadic.dyadicRowsGuard 20084 (2^9703) = true := by native_decide

#print axioms arithmeticWitness500_dyadicGuard

end Nuttall
