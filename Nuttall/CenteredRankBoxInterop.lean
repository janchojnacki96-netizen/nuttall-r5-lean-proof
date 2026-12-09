import Nuttall.CenteredRankPureArithmetic
import Nuttall.CenteredShiftRoundedInterval
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure.BoxInterop

open W5
open scoped BigOperators

open private scale point add neg sub rnd asQ qmul mul ratio sum absUnits weight
  roundedPower from Nuttall.CenteredRankPureArithmetic
open private boxIntMidpoint from Nuttall.CenteredShiftInterval

def box (a : Box) : SmallShiftInterval.Box := ⟨a.lo,a.hi⟩
def qbox (a : QBox) : QInterval := ⟨a.lo,a.hi⟩

theorem box_point (x : ℤ) : box (point x) = SmallShiftInterval.point x := rfl
theorem box_add (a b : Box) : box (add a b) = (box a).add (box b) := rfl
theorem box_neg (a : Box) : box (neg a) = (box a).neg := rfl
theorem box_sub (a b : Box) : box (sub a b) = (box a).sub (box b) := by
  cases a; cases b
  rfl
theorem box_mul (a b : Box) : box (mul a b) = SmallShiftInterval.mul (box a) (box b) := rfl
theorem box_ratio (a b : ℕ) : box (ratio a b) = SmallShiftInterval.ratio a b := rfl
theorem box_absUnits (a : Box) : absUnits a = SmallShiftInterval.absUnits (box a) := rfl
theorem box_rnd (I : QBox) : box (rnd I) = SmallShiftInterval.round (qbox I) := rfl

theorem box_sum {α : Type*} (s : Finset α) (f : α → Box) :
    box (sum s f) = SmallShiftInterval.sum s (fun a => box (f a)) := rfl

theorem box_weight (A : Box) (n : ℕ) :
    box (weight A n) = multiplyByWideReciprocalSqrt (box A) n := by
  cases A
  rfl

theorem box_roundedPower (M : ℕ) (lo hi : ℤ) :
    box (roundedPower M lo hi) = roundCenteredPower M lo hi := by
  cases M <;> rfl

def fastTranslate (M : ℕ) (D : Box) (A : Array ℤ) (p : ℕ) : ℤ :=
  let c := (D.lo+D.hi)/2
  let powers := Array.ofFn fun k : Fin (M+1) => c^k.val
  let factors := Array.ofFn fun p : Fin (M+1) => Array.ofFn fun k : Fin (M-p.val+1) =>
    (Nat.choose (k.val+p.val) p.val:ℤ)*(powers[k.val]?.getD 0)
  ∑ k ∈ Finset.range (M-p+1),
    ((factors[p]?.getD #[])[k]?.getD 0)*A[k+p]?.getD 0

theorem translated_eq (M : ℕ) (D : Box) (A : Array ℤ) {p : ℕ} (hp : p ≤ M) :
    (cachedCenteredBoxTranslation M (box D)).translate (fun k => A[k]?.getD 0) p =
      fastTranslate M D A p := by
  simp [cachedCenteredBoxTranslation,boxIntMidpoint,hp,fastTranslate,box]

theorem rawBox_eq (M : ℕ) (D : Box) (A : Array ℤ) :
    (let B := fastTranslate M D A
     let c := (D.lo+D.hi)/2
     let V := centeredIntegerRemainder B M (max (c-D.lo).natAbs (D.hi-c).natAbs)
     box (roundedPower M (B 0-(V:ℤ)) (B 0+(V:ℤ)))) =
    centeredRawShiftRounded M (box D) (cachedCenteredBoxTranslation M (box D))
      (fun a => A[a]?.getD 0) := by
  let B := (cachedCenteredBoxTranslation M (box D)).translate (fun a => A[a]?.getD 0)
  let c := (D.lo+D.hi)/2
  let R := max (c-D.lo).natAbs (D.hi-c).natAbs
  have hc : B 0 = fastTranslate M D A 0 := translated_eq M D A (Nat.zero_le M)
  have he : centeredIntegerRemainder B M R =
      centeredIntegerRemainder (fastTranslate M D A) M R := by
    unfold centeredIntegerRemainder
    apply Finset.sum_congr rfl
    intro k hk
    have H : k+1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have E : B (k+1) = fastTranslate M D A (k+1) := translated_eq M D A H
    rw [E]
  change box (roundedPower M _ _) =
    roundCenteredPower M (B 0-(centeredIntegerRemainder B M R:ℤ))
      (B 0+(centeredIntegerRemainder B M R:ℤ))
  rw [box_roundedPower,hc,he]

#print axioms rawBox_eq

end Nuttall.CenteredPure.BoxInterop
