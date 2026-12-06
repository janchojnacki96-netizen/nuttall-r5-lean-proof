import Nuttall.CenteredRank28Order28SharedBands3To4
import Nuttall.CenteredRank28Order28SharedBands5To6
import Nuttall.CenteredRank28Order28SharedBands7To8
import Nuttall.CenteredRank28Order28SharedBands9To10
import Nuttall.CenteredRank28Order28SharedBands11To11

namespace Nuttall

open CenteredPure

/-- Assemble the five independent exact bands without an extra native
decision. This is only the numerical part of the order-27 argument. -/
theorem centeredRank28Order28SharedBands_checked :
    checkOrderGridHorner 28 28 124 11 = true := by
  rw [← checkOrderGridSharedEnvelope_eq,checkOrderGridSharedEnvelope_eq_bandSlice]
  have h4 := centeredRank28Order28SharedBands3To4_checked
  have h6 := checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=2) (m:=2) h4 centeredRank28Order28SharedBands5To6_checked
  have h8 := checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=4) (m:=2) h6 centeredRank28Order28SharedBands7To8_checked
  have h10 := checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=6) (m:=2) h8 centeredRank28Order28SharedBands9To10_checked
  exact checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=8) (m:=1) h10 centeredRank28Order28SharedBands11To11_checked

#print axioms centeredRank28Order28SharedBands_checked

end Nuttall
