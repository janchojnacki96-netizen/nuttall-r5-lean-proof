import Nuttall.CenteredRankSingleHorner
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open private logUnits coeffBank from Nuttall.CenteredRankPureArithmetic
open private singleTree from Nuttall.CenteredRankSingleArithmetic
open private hornerFromBank from Nuttall.CenteredRankSingleHorner

def orderBandFirst (K : ℕ) : ℕ := 128*logUnits K/(2^33)
def orderBandCount (b K : ℕ) : ℕ :=
  min (128*b/100) (128*(logUnits (K+1)+1)/(2^33))+1-orderBandFirst K

/-- All base cells for all used active-knot counts, sharing one exact
coefficient bank for this fixed rank and leading order. -/
def checkOrderGridHorner (r q b Kmax : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => hornerFromBank M q A D
  (List.range' 3 (Kmax-2)).all fun K =>
    (List.range' (orderBandFirst K) (orderBandCount b K)).all
      (singleTree raw M q b K 4 128)

theorem checkOrderGridHorner_eq (r q b Kmax : ℕ) :
    checkOrderGridHorner r q b Kmax =
      (List.range' 3 (Kmax-2)).all (fun K =>
        checkSingleChunk r q b K (orderBandFirst K) (orderBandCount b K)) := by
  simp only [← checkSingleChunkHorner_eq,checkOrderGridHorner,checkSingleChunkHorner]

#print axioms checkOrderGridHorner_eq

end Nuttall.CenteredPure
