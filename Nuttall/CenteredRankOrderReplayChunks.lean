import Nuttall.CenteredRankOrderReplay
import Nuttall.CenteredRankSingleChunkMerge
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open private coeffBank from Nuttall.CenteredRankPureArithmetic
open private singleTree from Nuttall.CenteredRankSingleArithmetic
open private hornerFromBank from Nuttall.CenteredRankSingleHorner

/-- Independently replay consecutive active-knot bands, with one bank
of coefficients shared within the current leading square. -/
def checkOrderBandSliceHorner (r q b first len : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => hornerFromBank M q A D
  (List.range' first len).all fun K =>
    (List.range' (orderBandFirst K) (orderBandCount b K)).all
      (singleTree raw M q b K 4 128)

theorem checkOrderGridHorner_eq_bandSlice (r q b Kmax : ℕ) :
    checkOrderGridHorner r q b Kmax = checkOrderBandSliceHorner r q b 3 (Kmax-2) := rfl

theorem checkOrderBandSliceHorner_append (r q b first n m : ℕ) :
    checkOrderBandSliceHorner r q b first (n+m) =
      (checkOrderBandSliceHorner r q b first n &&
        checkOrderBandSliceHorner r q b (first+n) m) := by
  simp only [checkOrderBandSliceHorner,← List.range'_append_1,List.all_append]

/-- Merge separately audited consecutive bands without a native test. -/
theorem checkOrderBandSliceHorner_of_append {r q b first n m : ℕ}
    (h₁ : checkOrderBandSliceHorner r q b first n = true)
    (h₂ : checkOrderBandSliceHorner r q b (first+n) m = true) :
    checkOrderBandSliceHorner r q b first (n+m) = true := by
  rw [checkOrderBandSliceHorner_append,h₁,h₂]
  rfl

theorem checkSingleChunkHorner_of_append {r q b K j n m : ℕ}
    (h₁ : checkSingleChunkHorner r q b K j n = true)
    (h₂ : checkSingleChunkHorner r q b K (j+n) m = true) :
    checkSingleChunkHorner r q b K j (n+m) = true := by
  simp only [checkSingleChunkHorner_eq] at h₁ h₂ ⊢
  exact checkSingleChunk_of_append h₁ h₂

#print axioms checkOrderBandSliceHorner_of_append
#print axioms checkSingleChunkHorner_of_append

end Nuttall.CenteredPure
