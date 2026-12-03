import Nuttall.CenteredRankOrderReplay
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open scoped BigOperators

open private rows point coeffBank roundedPower logUnits from Nuttall.CenteredRankPureArithmetic
open private singleTree from Nuttall.CenteredRankSingleArithmetic
open private translatedHornerStep from Nuttall.CenteredHornerShift
open private rawBoxHorner hornerFromBank from Nuttall.CenteredRankSingleHorner

/-- Evaluate the positive error polynomial by Horner, avoiding
independent large powers and products for every matrix entry. -/
def centeredAbsEnvelopeHorner (R : ℕ) : (ℕ → ℤ) → ℕ → ℕ
  | _, 0 => 0
  | A, m+1 => R*((A 1).natAbs + centeredAbsEnvelopeHorner R (fun j => A (j+1)) m)

theorem centeredAbsEnvelopeHorner_eq (A : ℕ → ℤ) (m R : ℕ) :
    centeredAbsEnvelopeHorner R A m = Primitives.centeredIntegerRemainder A m R := by
  induction m generalizing A with
  | zero => simp [centeredAbsEnvelopeHorner,Primitives.centeredIntegerRemainder]
  | succ m ih =>
    rw [centeredAbsEnvelopeHorner,ih,Primitives.centeredIntegerRemainder,
      Primitives.centeredIntegerRemainder,Finset.sum_range_succ',mul_add,Finset.mul_sum]
    simp only [zero_add,pow_one]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ R (k+1)]
      ring
    · exact mul_comm _ _

private theorem centeredHorner_zero_const (A : ℕ → ℤ) (M q : ℕ) :
    (centeredHorner A 0 M q)[0]?.getD 0 = A 0 := by
  cases M with
  | zero =>
    simp [centeredHorner,Array.getElem?_ofFn]
  | succ m =>
    simp [centeredHorner,translatedHornerStep,Array.getElem?_ofFn]

private def rawBoxEnvelopeHorner (M : ℕ) (D : Box) (A : Array ℤ) : Box :=
  if D.lo=0 ∧ D.hi=0 then
    roundedPower M (A[0]?.getD 0) (A[0]?.getD 0)
  else
    let c := (D.lo+D.hi)/2
    let R := max (c-D.lo).natAbs (D.hi-c).natAbs
    let H := centeredHorner (fun j => A[j]?.getD 0) c M M
    let B (p : ℕ) := H[p]?.getD 0
    let V := centeredAbsEnvelopeHorner R B M
    roundedPower M (B 0-(V:ℤ)) (B 0+(V:ℤ))

private theorem rawBoxEnvelopeHorner_eq (M : ℕ) (D : Box) (A : Array ℤ) :
    rawBoxEnvelopeHorner M D A = rawBoxHorner M D A := by
  unfold rawBoxEnvelopeHorner
  split
  · rename_i h
    simp [rawBoxHorner,h.1,h.2,centeredHorner_zero_const,
      Primitives.centeredIntegerRemainder,zero_pow (Nat.succ_ne_zero _)]
  · simp only [rawBoxHorner,centeredAbsEnvelopeHorner_eq]

private def envelopeHornerFromBank (M q : ℕ) (bank : Array (Array (Array ℤ))) (D : Box) :
    Array (Array Box) :=
  let raw := Array.ofFn fun i : Fin q => Array.ofFn fun j : Fin (i.val+1) =>
    let A := (bank[i.val]?.getD #[])[j.val]?.getD #[]
    rawBoxEnvelopeHorner M D A
  rows q fun i j => ((raw[max i j]?.getD #[])[min i j]?).getD (point 0)

private theorem envelopeHornerFromBank_eq (M q : ℕ) (bank : Array (Array (Array ℤ))) (D : Box) :
    envelopeHornerFromBank M q bank D = hornerFromBank M q bank D := by
  simp only [envelopeHornerFromBank,hornerFromBank,rawBoxEnvelopeHorner_eq]

/-- Same exact Boolean as the current checker, including for dyadic
subdivision, but with a Horner envelope and a constant-zero shortcut. -/
def checkSingleChunkEnvelopeHorner (r q b K j len : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => envelopeHornerFromBank M q A D
  (List.range' j len).all (singleTree raw M q b K 4 128)

theorem checkSingleChunkEnvelopeHorner_eq (r q b K j len : ℕ) :
    checkSingleChunkEnvelopeHorner r q b K j len = checkSingleChunkHorner r q b K j len := by
  simp only [checkSingleChunkEnvelopeHorner,checkSingleChunkHorner,envelopeHornerFromBank_eq]

def checkOrderGridEnvelopeHorner (r q b Kmax : ℕ) : Bool :=
  (List.range' 3 (Kmax-2)).all fun K =>
    checkSingleChunkEnvelopeHorner r q b K (orderBandFirst K) (orderBandCount b K)

theorem checkOrderGridEnvelopeHorner_eq (r q b Kmax : ℕ) :
    checkOrderGridEnvelopeHorner r q b Kmax = checkOrderGridHorner r q b Kmax := by
  rw [checkOrderGridHorner_eq]
  simp only [checkOrderGridEnvelopeHorner,checkSingleChunkEnvelopeHorner_eq,checkSingleChunkHorner_eq]

#print axioms centeredAbsEnvelopeHorner_eq
#print axioms checkOrderGridEnvelopeHorner_eq

end Nuttall.CenteredPure
