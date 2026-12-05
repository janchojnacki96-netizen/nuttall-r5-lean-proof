import Nuttall.PointWitnessDyadicCoverage
import Nuttall.PointWitnessRank500Row445Trim
import Nuttall.PointWitnessRank500Row446Trim
import Nuttall.PointWitnessRank500Row447Trim
import Nuttall.PointWitnessRank500Row448Trim
import Nuttall.PointWitnessRank500Row449Trim

namespace Nuttall

theorem arithmeticWitness500_rows445To449_composed :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 445 5 = true := by
  have h445 := arithmeticWitness500_row445_trim_sound
  have h446 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 445) (n := 1) (m := 1) h445 arithmeticWitness500_row446_trim_sound
  have h447 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 445) (n := 2) (m := 1) h446 arithmeticWitness500_row447_trim_sound
  have h448 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 445) (n := 3) (m := 1) h447 arithmeticWitness500_row448_trim_sound
  have h449 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 445) (n := 4) (m := 1) h448 arithmeticWitness500_row449_trim_sound
  exact h449

#print axioms arithmeticWitness500_rows445To449_composed

end Nuttall
