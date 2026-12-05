import Nuttall.PointWitnessDyadicCoverage
import Nuttall.PointWitnessRank500Rows50To54Short
import Nuttall.PointWitnessRank500Rows55To59Short
import Nuttall.PointWitnessRank500Rows60To64Short
import Nuttall.PointWitnessRank500Rows65To69Short
import Nuttall.PointWitnessRank500Rows70To74Short
import Nuttall.PointWitnessRank500Rows75To79Short
import Nuttall.PointWitnessRank500Rows80To84Short
import Nuttall.PointWitnessRank500Rows85To89Short
import Nuttall.PointWitnessRank500Rows90To94Short
import Nuttall.PointWitnessRank500Rows95To99Short
import Nuttall.PointWitnessRank500Rows100To124Trim
import Nuttall.PointWitnessRank500Rows125To134Trim
import Nuttall.PointWitnessRank500Rows135To144Trim
import Nuttall.PointWitnessRank500Rows145To154Trim
import Nuttall.PointWitnessRank500Rows155To164Trim
import Nuttall.PointWitnessRank500Rows165To179Trim
import Nuttall.PointWitnessRank500Rows180To194Trim
import Nuttall.PointWitnessRank500Rows195To209Trim
import Nuttall.PointWitnessRank500Rows210To224Trim
import Nuttall.PointWitnessRank500Rows225To234Trim

namespace Nuttall

/-- The gap-free rows 50 through 234 of the integer residual check. -/
theorem arithmeticWitness500_rows50To234 :
    arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 50 185 = true := by
  have h54 := arithmeticWitness500_rows50To54
  have h59 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 5) (m := 5) h54 arithmeticWitness500_rows55To59
  have h64 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 10) (m := 5) h59 arithmeticWitness500_rows60To64
  have h69 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 15) (m := 5) h64 arithmeticWitness500_rows65To69
  have h74 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 20) (m := 5) h69 arithmeticWitness500_rows70To74
  have h79 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 25) (m := 5) h74 arithmeticWitness500_rows75To79
  have h84 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 30) (m := 5) h79 arithmeticWitness500_rows80To84
  have h89 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 35) (m := 5) h84 arithmeticWitness500_rows85To89
  have h94 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 40) (m := 5) h89 arithmeticWitness500_rows90To94
  have h99 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 45) (m := 5) h94 arithmeticWitness500_rows95To99
  have h124 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 50) (m := 25) h99 arithmeticWitness500_rows100To124_trim_sound
  have h134 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 75) (m := 10) h124 arithmeticWitness500_rows125To134_trim_sound
  have h144 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 85) (m := 10) h134 arithmeticWitness500_rows135To144_trim_sound
  have h154 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 95) (m := 10) h144 arithmeticWitness500_rows145To154_trim_sound
  have h164 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 105) (m := 10) h154 arithmeticWitness500_rows155To164_trim_sound
  have h179 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 115) (m := 15) h164 arithmeticWitness500_rows165To179_trim_sound
  have h194 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 130) (m := 15) h179 arithmeticWitness500_rows180To194_trim_sound
  have h209 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 145) (m := 15) h194 arithmeticWitness500_rows195To209_trim_sound
  have h224 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 160) (m := 15) h209 arithmeticWitness500_rows210To224_trim_sound
  have h234 := PointWitnessArithmeticData.dyadicRowsChunk_of_append arithmeticWitness500Dyadic
    (b := 20084) (q := 500) (j := 50) (n := 175) (m := 10) h224 arithmeticWitness500_rows225To234_trim_sound
  exact h234

#print axioms arithmeticWitness500_rows50To234

end Nuttall
