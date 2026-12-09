import Nuttall.PointWitnessRank500DyadicData
import Nuttall.PointWitnessDyadicRows

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem arithmeticWitness500_rows0To24 :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 0 25 = true := by native_decide

#print axioms arithmeticWitness500_rows0To24

end Nuttall
