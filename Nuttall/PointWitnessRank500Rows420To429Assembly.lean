import Nuttall.PointWitnessDyadicCoverage
import Nuttall.PointWitnessRank500Rows420To424Trim
import Nuttall.PointWitnessRank500Rows425To429Trim

namespace Nuttall

theorem arithmeticWitness500_rows420To429_composed :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 420 10 = true := by
  have h424 := arithmeticWitness500_rows420To424_trim_sound
  have h429 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 420) (n := 5) (m := 5) h424 arithmeticWitness500_rows425To429_trim_sound
  exact h429

#print axioms arithmeticWitness500_rows420To429_composed

end Nuttall
