import Nuttall.CenteredRankSingleEnvelopeHorner
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open private coeffBank from Nuttall.CenteredRankPureArithmetic
open private singleTree from Nuttall.CenteredRankSingleArithmetic
open private envelopeHornerFromBank envelopeHornerFromBank_eq from Nuttall.CenteredRankSingleEnvelopeHorner

/-- Reuse the coefficient bank across every active band while retaining
the exact same Horner envelope and dyadic subdivision. -/
def checkOrderGridSharedEnvelope (r q b Kmax : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => envelopeHornerFromBank M q A D
  (List.range' 3 (Kmax-2)).all fun K =>
    (List.range' (orderBandFirst K) (orderBandCount b K)).all
      (singleTree raw M q b K 4 128)

theorem checkOrderGridSharedEnvelope_eq (r q b Kmax : ℕ) :
    checkOrderGridSharedEnvelope r q b Kmax = checkOrderGridHorner r q b Kmax := by
  simp only [checkOrderGridSharedEnvelope,checkOrderGridHorner,envelopeHornerFromBank_eq]

#print axioms checkOrderGridSharedEnvelope_eq

end Nuttall.CenteredPure
