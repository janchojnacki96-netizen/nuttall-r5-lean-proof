import Nuttall.CenteredRankSingleArithmetic
import Nuttall.CenteredHornerShift
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open scoped BigOperators

open private rows point coeffBank rawFromBank roundedPower from Nuttall.CenteredRankPureArithmetic
open private singleTree from Nuttall.CenteredRankSingleArithmetic

private def cachedTranslate (M : ℕ) (c : ℤ) (A : Array ℤ) (p : ℕ) : ℤ :=
  let powers := Array.ofFn fun k : Fin (M+1) => c^k.val
  let factors := Array.ofFn fun p : Fin (M+1) =>
    Array.ofFn fun k : Fin (M-p.val+1) =>
      (Nat.choose (k.val+p.val) p.val:ℤ)*(powers[k.val]?.getD 0)
  ∑ k ∈ Finset.range (M-p+1),
    ((factors[p]?.getD #[])[k]?.getD 0)*A[k+p]?.getD 0

private theorem cachedTranslate_eq (M : ℕ) (c : ℤ) (A : Array ℤ) {p : ℕ} (hp : p ≤ M) :
    cachedTranslate M c A p = centeredIntegerCoeff (fun j => A[j]?.getD 0) M c p := by
  unfold cachedTranslate centeredIntegerCoeff
  apply Finset.sum_congr rfl
  intro k hk
  have hp₁ : p < M+1 := Nat.lt_succ_of_le hp
  have hk₁ : k < M-p+1 := Finset.mem_range.mp hk
  have hk₂ : k < M+1 := by omega
  simp only [Array.getElem?_ofFn,dite_eq_left hp₁,Option.getD_some,
    dite_eq_left hk₁,dite_eq_left hk₂]
  ring

private theorem hornerRemainder_eq (A : Array ℤ) (M R : ℕ) (c : ℤ) :
    Primitives.centeredIntegerRemainder
      (fun p => (centeredHorner (fun j => A[j]?.getD 0) c M M)[p]?.getD 0) M R =
      Primitives.centeredIntegerRemainder (cachedTranslate M c A) M R := by
  unfold Primitives.centeredIntegerRemainder
  apply Finset.sum_congr rfl
  intro k hk
  have h : k+1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  change ((centeredHorner (fun j => A[j]?.getD 0) c M M)[k+1]?.getD 0).natAbs *
    R^(k+1) = (cachedTranslate M c A (k+1)).natAbs * R^(k+1)
  rw [centeredHorner_eq_centeredIntegerCoeff _ _ h,cachedTranslate_eq _ _ _ h]

private def rawBoxHorner (M : ℕ) (D : Box) (A : Array ℤ) : Box :=
  let c := (D.lo+D.hi)/2
  let R := max (c-D.lo).natAbs (D.hi-c).natAbs
  let H := centeredHorner (fun j => A[j]?.getD 0) c M M
  let B (p : ℕ) := H[p]?.getD 0
  let V := Primitives.centeredIntegerRemainder B M R
  roundedPower M (B 0-(V:ℤ)) (B 0+(V:ℤ))

private theorem rawBoxHorner_eq (M : ℕ) (D : Box) (A : Array ℤ) :
    rawBoxHorner M D A =
      (let c := (D.lo+D.hi)/2
       let R := max (c-D.lo).natAbs (D.hi-c).natAbs
       let B := cachedTranslate M c A
       let V := Primitives.centeredIntegerRemainder B M R
       roundedPower M (B 0-(V:ℤ)) (B 0+(V:ℤ))) := by
  dsimp only [rawBoxHorner]
  rw [hornerRemainder_eq,centeredHorner_eq_centeredIntegerCoeff _ _ (Nat.zero_le M),
    cachedTranslate_eq _ _ _ (Nat.zero_le M)]

private def hornerFromBank (M q : ℕ) (bank : Array (Array (Array ℤ))) (D : Box) :
    Array (Array Box) :=
  let raw := Array.ofFn fun i : Fin q => Array.ofFn fun j : Fin (i.val+1) =>
    let A := (bank[i.val]?.getD #[])[j.val]?.getD #[]
    rawBoxHorner M D A
  rows q fun i j => ((raw[max i j]?.getD #[])[min i j]?).getD (point 0)

private theorem hornerFromBank_eq (M q : ℕ) (bank : Array (Array (Array ℤ))) (D : Box) :
    hornerFromBank M q bank D = rawFromBank M q bank D := by
  simp only [hornerFromBank,rawBoxHorner_eq]
  rfl

/-- Executable alternative for a single matrix order, with exactly the
same Boolean result and the same rounding, using Horner translation. -/
def checkSingleChunkHorner (r q b K j len : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => hornerFromBank M q A D
  (List.range' j len).all (singleTree raw M q b K 4 128)

theorem checkSingleChunkHorner_eq (r q b K j len : ℕ) :
    checkSingleChunkHorner r q b K j len = checkSingleChunk r q b K j len := by
  simp only [checkSingleChunkHorner,checkSingleChunk,hornerFromBank_eq]

#print axioms checkSingleChunkHorner_eq

end Nuttall.CenteredPure
