import Nuttall.PointWitnessRank500DyadicData
import Nuttall.PointWitnessDyadicRowsShort

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem arithmeticWitness500_rows75To79Short_checked :
    arithmeticWitness500Dyadic.dyadicRowsChunkShort 20084 500 75 5 = true := by native_decide

theorem arithmeticWitness500_rows75To79 :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 75 5 = true := by
  rw [← PointWitnessArithmeticData.dyadicRowsChunkShort_eq]
  exact arithmeticWitness500_rows75To79Short_checked

#print axioms arithmeticWitness500_rows75To79

end Nuttall
