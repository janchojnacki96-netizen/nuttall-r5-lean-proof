import Nuttall.PointWitnessDyadicCoverage
import Nuttall.PointWitnessRank500Row415Trim
import Nuttall.PointWitnessRank500Row416Trim
import Nuttall.PointWitnessRank500Row417Trim
import Nuttall.PointWitnessRank500Row418Trim
import Nuttall.PointWitnessRank500Row419Trim

namespace Nuttall

theorem arithmeticWitness500_rows415To419_composed :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 415 5 = true := by
  have h415 := arithmeticWitness500_row415_trim_sound
  have h416 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 415) (n := 1) (m := 1) h415 arithmeticWitness500_row416_trim_sound
  have h417 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 415) (n := 2) (m := 1) h416 arithmeticWitness500_row417_trim_sound
  have h418 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 415) (n := 3) (m := 1) h417 arithmeticWitness500_row418_trim_sound
  have h419 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 415) (n := 4) (m := 1) h418 arithmeticWitness500_row419_trim_sound
  exact h419

#print axioms arithmeticWitness500_rows415To419_composed

end Nuttall
