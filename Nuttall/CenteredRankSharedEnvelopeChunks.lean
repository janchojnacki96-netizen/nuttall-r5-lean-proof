import Nuttall.CenteredRankSharedEnvelope
import Nuttall.CenteredRankOrderReplayChunks
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open private coeffBank from Nuttall.CenteredRankPureArithmetic
open private singleTree from Nuttall.CenteredRankSingleArithmetic
open private hornerFromBank from Nuttall.CenteredRankSingleHorner
open private envelopeHornerFromBank envelopeHornerFromBank_eq from Nuttall.CenteredRankSingleEnvelopeHorner

/-- Restart an exact envelope replay on a consecutive set of knot bands. -/
def checkOrderBandSliceSharedEnvelope (r q b first len : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => envelopeHornerFromBank M q A D
  (List.range' first len).all fun K =>
    (List.range' (orderBandFirst K) (orderBandCount b K)).all
      (singleTree raw M q b K 4 128)

theorem checkOrderGridSharedEnvelope_eq_bandSlice (r q b Kmax : ℕ) :
    checkOrderGridSharedEnvelope r q b Kmax =
      checkOrderBandSliceSharedEnvelope r q b 3 (Kmax-2) := rfl

theorem checkOrderBandSliceSharedEnvelope_eq (r q b first len : ℕ) :
    checkOrderBandSliceSharedEnvelope r q b first len =
      checkOrderBandSliceHorner r q b first len := by
  simp only [checkOrderBandSliceSharedEnvelope,checkOrderBandSliceHorner,
    envelopeHornerFromBank_eq]

theorem checkOrderBandSliceSharedEnvelope_of_append {r q b first n m : ℕ}
    (h₁ : checkOrderBandSliceSharedEnvelope r q b first n = true)
    (h₂ : checkOrderBandSliceSharedEnvelope r q b (first+n) m = true) :
    checkOrderBandSliceSharedEnvelope r q b first (n+m) = true := by
  simp only [checkOrderBandSliceSharedEnvelope_eq] at h₁ h₂ ⊢
  exact checkOrderBandSliceHorner_of_append h₁ h₂

#print axioms checkOrderBandSliceSharedEnvelope_of_append

end Nuttall.CenteredPure
