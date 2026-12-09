import Nuttall.PointWitnessDyadicCoverage
import Nuttall.PointWitnessRank500Row435Trim
import Nuttall.PointWitnessRank500Row436Trim
import Nuttall.PointWitnessRank500Row437Trim
import Nuttall.PointWitnessRank500Row438Trim
import Nuttall.PointWitnessRank500Row439Trim

namespace Nuttall

theorem arithmeticWitness500_rows435To439_composed :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 435 5 = true := by
  have h435 := arithmeticWitness500_row435_trim_sound
  have h436 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 435) (n := 1) (m := 1) h435 arithmeticWitness500_row436_trim_sound
  have h437 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 435) (n := 2) (m := 1) h436 arithmeticWitness500_row437_trim_sound
  have h438 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 435) (n := 3) (m := 1) h437 arithmeticWitness500_row438_trim_sound
  have h439 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 435) (n := 4) (m := 1) h438 arithmeticWitness500_row439_trim_sound
  exact h439

#print axioms arithmeticWitness500_rows435To439_composed

end Nuttall
