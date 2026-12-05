import Nuttall.PointWitnessDyadicCoverage
import Nuttall.PointWitnessRank500Row440Trim
import Nuttall.PointWitnessRank500Row441Trim
import Nuttall.PointWitnessRank500Row442Trim
import Nuttall.PointWitnessRank500Row443Trim
import Nuttall.PointWitnessRank500Row444Trim

namespace Nuttall

theorem arithmeticWitness500_rows440To444_composed :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 440 5 = true := by
  have h440 := arithmeticWitness500_row440_trim_sound
  have h441 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 440) (n := 1) (m := 1) h440 arithmeticWitness500_row441_trim_sound
  have h442 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 440) (n := 2) (m := 1) h441 arithmeticWitness500_row442_trim_sound
  have h443 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 440) (n := 3) (m := 1) h442 arithmeticWitness500_row443_trim_sound
  have h444 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 440) (n := 4) (m := 1) h443 arithmeticWitness500_row444_trim_sound
  exact h444

#print axioms arithmeticWitness500_rows440To444_composed

end Nuttall
