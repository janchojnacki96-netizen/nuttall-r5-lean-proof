import Nuttall.PointWitnessDyadicCoverage
import Nuttall.PointWitnessRank500Rows375To379Trim
import Nuttall.PointWitnessRank500Rows380To384Trim
import Nuttall.PointWitnessRank500Rows385To389Trim
import Nuttall.PointWitnessRank500Rows390To394Trim
import Nuttall.PointWitnessRank500Rows395To399Trim
import Nuttall.PointWitnessRank500Rows400To404Trim
import Nuttall.PointWitnessRank500Rows405To409Trim
import Nuttall.PointWitnessRank500Rows410To414Trim
import Nuttall.PointWitnessRank500Rows420To429Assembly
import Nuttall.PointWitnessRank500Rows430To434Trim

namespace Nuttall

/-- Combine the verified middle and late blocks without rerunning
the existing arithmetic computations. The remaining blocks are explicit
premises; real-matrix errors are separate still. -/
theorem arithmeticWitness500_check_of_four_gap_blocks
    (hprefix : arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 0 375 = true)
    (h415 : arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 415 5 = true)
    (h435 : arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 435 15 = true)
    (hfinal : arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 450 50 = true)
    : arithmeticWitness500Dyadic.check 500 = true := by
  let d := arithmeticWitness500Dyadic
  have H375 := hprefix
  have H380 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=375) (m:=5) H375 arithmeticWitness500_rows375To379_trim_sound
  have H385 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=380) (m:=5) H380 arithmeticWitness500_rows380To384_trim_sound
  have H390 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=385) (m:=5) H385 arithmeticWitness500_rows385To389_trim_sound
  have H395 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=390) (m:=5) H390 arithmeticWitness500_rows390To394_trim_sound
  have H400 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=395) (m:=5) H395 arithmeticWitness500_rows395To399_trim_sound
  have H405 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=400) (m:=5) H400 arithmeticWitness500_rows400To404_trim_sound
  have H410 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=405) (m:=5) H405 arithmeticWitness500_rows405To409_trim_sound
  have H415 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=410) (m:=5) H410 arithmeticWitness500_rows410To414_trim_sound
  have H420 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=415) (m:=5) H415 h415
  have H430 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=420) (m:=10) H420 arithmeticWitness500_rows420To429_composed
  have H435 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=430) (m:=5) H430 arithmeticWitness500_rows430To434_trim_sound
  have H450 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=435) (m:=15) H435 h435
  have H500 := d.dyadicRowsChunk_of_append (b:=20084) (q:=500) (j:=0)
    (n:=450) (m:=50) H450 hfinal
  apply d.check_of_dyadicRowsFull arithmeticWitness500_dyadicGuard.2
  change arithmeticWitness500Dyadic.dyadicRowsChunk 20084 500 0 arithmeticWitness500Dyadic.dimension = true
  rw [arithmeticWitness500_dyadicGuard.1]
  exact H500

#print axioms arithmeticWitness500_check_of_four_gap_blocks

end Nuttall
