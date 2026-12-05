import Nuttall.CenteredRankBoxInterop

namespace Nuttall.CenteredPure.RawInterop

open BoxInterop
open private rows entry point rawFromBank from Nuttall.CenteredRankPureArithmetic

def mapRows (A : Array (Array Box)) : Array (Array SmallShiftInterval.Box) :=
  A.map (fun x => x.map box)

def semanticRows (k : ℕ) (f : ℕ → ℕ → SmallShiftInterval.Box) :
    Array (Array SmallShiftInterval.Box) :=
  Array.ofFn fun i : Fin k => Array.ofFn fun j : Fin k => f i.val j.val

def semanticEntry (A : Array (Array SmallShiftInterval.Box)) (i j : ℕ) :
    SmallShiftInterval.Box :=
  ((A[i]?.getD #[])[j]?).getD (SmallShiftInterval.point 0)

theorem mapRows_rows (k : ℕ) (f : ℕ → ℕ → Box) :
    mapRows (rows k f) = semanticRows k (fun i j => box (f i j)) := by
  simp only [mapRows,rows,semanticRows,Array.map_ofFn,Function.comp_def]

theorem mapRows_entry (A : Array (Array Box)) (i j : ℕ) :
    box (entry A i j) = semanticEntry (mapRows A) i j := by
  simp only [entry,semanticEntry,mapRows,Array.getElem?_map]
  cases h : A[i]? with
  | none => simp [h,box_point]
  | some a =>
    simp only [h,Option.map_some,Option.getD_some,Array.getElem?_map]
    cases a[j]? <;> simp [box_point]

def semanticRawFromBank (M q : ℕ) (bank : Array (Array (Array ℤ)))
    (D : SmallShiftInterval.Box) : Array (Array SmallShiftInterval.Box) :=
  let T := cachedCenteredBoxTranslation M D
  let raw := Array.ofFn fun i : Fin q => Array.ofFn fun j : Fin (i.val+1) =>
    let A := (bank[i.val]?.getD #[])[j.val]?.getD #[]
    centeredRawShiftRounded M D T (fun a => A[a]?.getD 0)
  semanticRows q fun i j =>
    ((raw[max i j]?.getD #[])[min i j]?).getD (SmallShiftInterval.point 0)

set_option maxHeartbeats 2000000 in
theorem mapRows_rawFromBank (M q : ℕ) (A : Array (Array (Array ℤ))) (D : Box) :
    mapRows (rawFromBank M q A D) = semanticRawFromBank M q A (box D) := by
  unfold rawFromBank semanticRawFromBank
  rw [mapRows_rows]
  apply congrArg (semanticRows q)
  funext i j
  have hmin : min i j < max i j + 1 := Nat.lt_succ_of_le ((min_le_left i j).trans (le_max_left i j))
  by_cases h : max i j < q
  · simp only [Array.getElem?_ofFn,dite_eq_left h,Option.getD_some,dite_eq_left hmin]
    simpa only [fastTranslate,centeredIntegerRemainder,Primitives.centeredIntegerRemainder,Array.getElem?_ofFn] using
      rawBox_eq M D ((A[max i j]?.getD #[])[min i j]?.getD #[])
  · simp only [Array.getElem?_ofFn,dite_eq_right h,Option.getD_none,Array.getElem?_empty,
      box_point]

#print axioms mapRows_rawFromBank

end Nuttall.CenteredPure.RawInterop
