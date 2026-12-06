import Nuttall.CenteredRank27Order27SharedBands3To4
import Nuttall.CenteredRank27Order27SharedBands5To6
import Nuttall.CenteredRank27Order27SharedBands7To8
import Nuttall.CenteredRank27Order27SharedBands9To10
import Nuttall.CenteredRank27Order27SharedBands11To11

namespace Nuttall

open CenteredPure

/-- Assemble the five independent exact bands without an extra native
decision. This is only the numerical part of the order-27 argument. -/
theorem centeredRank27Order27SharedBands_checked :
    checkOrderGridHorner 27 27 123 11 = true := by
  rw [← checkOrderGridSharedEnvelope_eq,checkOrderGridSharedEnvelope_eq_bandSlice]
  have h4 := centeredRank27Order27SharedBands3To4_checked
  have h6 := checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=2) (m:=2) h4 centeredRank27Order27SharedBands5To6_checked
  have h8 := checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=4) (m:=2) h6 centeredRank27Order27SharedBands7To8_checked
  have h10 := checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=6) (m:=2) h8 centeredRank27Order27SharedBands9To10_checked
  exact checkOrderBandSliceSharedEnvelope_of_append
    (first:=3) (n:=8) (m:=1) h10 centeredRank27Order27SharedBands11To11_checked

#print axioms centeredRank27Order27SharedBands_checked

end Nuttall
