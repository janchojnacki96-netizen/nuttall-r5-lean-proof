import Nuttall.PointWitnessRank500DyadicGuard
import Nuttall.PointWitnessDyadicRowsTrim

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem arithmeticWitness500_rows195To209Trim_checked :
    arithmeticWitness500Dyadic.dyadicRowsChunkTrim 20084 500 195 15 = true := by native_decide

theorem arithmeticWitness500_rows195To209_trim_sound :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 195 15 = true := by
  rw [← PointWitnessArithmeticData.dyadicRowsChunkTrim_eq _
    arithmeticWitness500_dyadicGuard.2]
  exact arithmeticWitness500_rows195To209Trim_checked

#print axioms arithmeticWitness500_rows195To209_trim_sound

end Nuttall
