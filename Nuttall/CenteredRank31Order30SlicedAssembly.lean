import Nuttall.CenteredRank31Order30SharedBands3To3
import Nuttall.CenteredRank31Order30SharedBands4To4
import Nuttall.CenteredRank31Order30SharedBands5To5
import Nuttall.CenteredRank31Order30SharedBands6To6
import Nuttall.CenteredRank31Order30SharedBands7To7
import Nuttall.CenteredRank31Order30SharedBands8To8
import Nuttall.CenteredRank31Order30SharedBands9To9
import Nuttall.CenteredRank31Order30SharedBands10To10
import Nuttall.CenteredRank31Order30SharedBands11To11
import Nuttall.CenteredRank31Order30SharedBands12To12

namespace Nuttall
theorem centeredRank31Order30_sliced_checked :
    CenteredPure.checkOrderGridHorner 31 30 126 12 = true := by
  have h3 := centeredRank31Order30SharedBands3To3_checked
  have h4 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=1) (m:=1)
    h3 centeredRank31Order30SharedBands4To4_checked
  have h5 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=2) (m:=1)
    h4 centeredRank31Order30SharedBands5To5_checked
  have h6 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=3) (m:=1)
    h5 centeredRank31Order30SharedBands6To6_checked
  have h7 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=4) (m:=1)
    h6 centeredRank31Order30SharedBands7To7_checked
  have h8 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=5) (m:=1)
    h7 centeredRank31Order30SharedBands8To8_checked
  have h9 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=6) (m:=1)
    h8 centeredRank31Order30SharedBands9To9_checked
  have h10 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=7) (m:=1)
    h9 centeredRank31Order30SharedBands10To10_checked
  have h11 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=8) (m:=1)
    h10 centeredRank31Order30SharedBands11To11_checked
  have h12 := CenteredPure.checkOrderGridSharedBandSlice_of_append
    (r:=31) (q:=30) (b:=126) (start:=3) (n:=9) (m:=1)
    h11 centeredRank31Order30SharedBands12To12_checked
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq,
    CenteredPure.checkOrderGridSharedEnvelope_eq_bandSlice]
  exact h12
#print axioms centeredRank31Order30_sliced_checked
end Nuttall
