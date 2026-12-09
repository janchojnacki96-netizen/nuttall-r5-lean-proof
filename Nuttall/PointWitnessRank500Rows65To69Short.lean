import Nuttall.PointWitnessRank500DyadicData
import Nuttall.PointWitnessDyadicRowsShort

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem arithmeticWitness500_rows65To69Short_checked :
    arithmeticWitness500Dyadic.dyadicRowsChunkShort 20084 500 65 5 = true := by native_decide

theorem arithmeticWitness500_rows65To69 :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 65 5 = true := by
  rw [← PointWitnessArithmeticData.dyadicRowsChunkShort_eq]
  exact arithmeticWitness500_rows65To69Short_checked

#print axioms arithmeticWitness500_rows65To69

end Nuttall
