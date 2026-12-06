import Nuttall.CenteredRankSharedEnvelope
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open private coeffBank from Nuttall.CenteredRankPureArithmetic
open private singleTree from Nuttall.CenteredRankSingleArithmetic
open private envelopeHornerFromBank from Nuttall.CenteredRankSingleEnvelopeHorner

/-- A restartable run of consecutive active-knot bands. Each slice
shares the coefficient bank across its bands and retains the exact
dyadic cell tree of the complete checker. -/
def checkOrderGridSharedBandSlice (r q b start len : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => envelopeHornerFromBank M q A D
  (List.range' start len).all fun K =>
    (List.range' (orderBandFirst K) (orderBandCount b K)).all
      (singleTree raw M q b K 4 128)

theorem checkOrderGridSharedEnvelope_eq_bandSlice (r q b Kmax : ℕ) :
    checkOrderGridSharedEnvelope r q b Kmax =
      checkOrderGridSharedBandSlice r q b 3 (Kmax-2) := rfl

theorem checkOrderGridSharedBandSlice_append (r q b start n m : ℕ) :
    checkOrderGridSharedBandSlice r q b start (n+m) =
      (checkOrderGridSharedBandSlice r q b start n &&
        checkOrderGridSharedBandSlice r q b (start+n) m) := by
  simp only [checkOrderGridSharedBandSlice,← List.range'_append_1,List.all_append]

theorem checkOrderGridSharedBandSlice_of_append {r q b start n m : ℕ}
    (h₁ : checkOrderGridSharedBandSlice r q b start n = true)
    (h₂ : checkOrderGridSharedBandSlice r q b (start+n) m = true) :
    checkOrderGridSharedBandSlice r q b start (n+m) = true := by
  rw [checkOrderGridSharedBandSlice_append,h₁,h₂]
  rfl

#print axioms checkOrderGridSharedBandSlice_of_append

end Nuttall.CenteredPure
