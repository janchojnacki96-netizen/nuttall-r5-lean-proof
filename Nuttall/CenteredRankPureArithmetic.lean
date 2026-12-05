import Nuttall.CenteredPureArithmeticPrimitives
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Nat

namespace Nuttall.CenteredPure

open scoped BigOperators

/-- Executable interval objects, separated from the analytic Wronskian
criterion. This replay still requires its compatibility theorem. -/
structure Box where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

structure QBox where
  lo : ℚ
  hi : ℚ

private def scale : ℕ := 2^40
private def point (x : ℤ) : Box := ⟨x*scale,x*scale⟩
private def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
private def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
private def sub (a b : Box) : Box := add a (neg b)
private def rnd (I : QBox) : Box := ⟨⌊I.lo*scale⌋,⌈I.hi*scale⌉⟩
private def asQ (A : Box) : QBox := ⟨(A.lo:ℚ)/scale,(A.hi:ℚ)/scale⟩
private def qmul (A B : QBox) : QBox :=
  let a := A.lo*B.lo
  let b := A.lo*B.hi
  let c := A.hi*B.lo
  let d := A.hi*B.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩

private def mul (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh) >>> (40:ℕ),
    -((-(max (max ll lh) (max hl hh))) >>> (40:ℕ))⟩

private def ratio (a b : ℕ) : Box := rnd ⟨(a:ℚ)/b,(a:ℚ)/b⟩
private def sum {α : Type*} (s : Finset α) (f : α → Box) : Box :=
  let ends := ∑ i ∈ s, let a := f i; (a.lo, a.hi)
  ⟨ends.1, ends.2⟩

private def absUnits (a : Box) : ℕ := max a.lo.natAbs a.hi.natAbs
private def weight (A : Box) (n : ℕ) : Box :=
  let D : ℕ := 2^96
  let t := Primitives.wideReciprocalSqrtFloor D n
  rnd (qmul (asQ A) ⟨(t:ℚ)/D,((t+1:ℕ):ℚ)/D⟩)

private def roundedPower (M : ℕ) (lo hi : ℤ) : Box :=
  match M with
  | 0 => ⟨lo*scale,hi*scale⟩
  | M+1 =>
      let d := scale^M
      ⟨lo/(d:ℤ),-((-hi)/(d:ℤ))⟩

private abbrev Rows := Array (Array Box)
private abbrev RawCoeffs := Array (Array (Array ℤ))

private def rows (k : ℕ) (f : ℕ → ℕ → Box) : Rows :=
  Array.ofFn fun i : Fin k => Array.ofFn fun j : Fin k => f i.val j.val
private def entry (A : Rows) (i j : ℕ) : Box :=
  ((A[i]?.getD #[])[j]?).getD (point 0)

private def coeffBank (M q : ℕ) : RawCoeffs :=
  Array.ofFn fun i : Fin q => Array.ofFn fun j : Fin (i.val+1) =>
    Array.ofFn fun a : Fin (M+1) => Primitives.scaledShiftCoeffInt scale M i.val j.val a.val

private def rawFromBank (M q : ℕ) (bank : RawCoeffs) (D : Box) : Rows :=
  let c := (D.lo+D.hi)/2
  let R := max (c-D.lo).natAbs (D.hi-c).natAbs
  let powers := Array.ofFn fun k : Fin (M+1) => c^k.val
  let factors := Array.ofFn fun p : Fin (M+1) => Array.ofFn fun k : Fin (M-p.val+1) =>
    (Nat.choose (k.val+p.val) p.val:ℤ)*(powers[k.val]?.getD 0)
  let raw := Array.ofFn fun i : Fin q => Array.ofFn fun j : Fin (i.val+1) =>
    let A := (bank[i.val]?.getD #[])[j.val]?.getD #[]
    let B (p : ℕ) := ∑ k ∈ Finset.range (M-p+1),
      ((factors[p]?.getD #[])[k]?.getD 0)*A[k+p]?.getD 0
    let V := Primitives.centeredIntegerRemainder B M R
    roundedPower M (B 0-(V:ℤ)) (B 0+(V:ℤ))
  rows q fun i j => ((raw[max i j]?.getD #[])[min i j]?).getD (point 0)

private def makeRaw (r : ℕ) : ℕ → ℕ → Box → Rows :=
  let cache : Array RawCoeffs := Array.ofFn fun q : Fin (r+1) => coeffBank (r+q.val-2) q.val
  fun M q D =>
    if q < r+1 ∧ M = r+q-2 then rawFromBank M q (cache[q]?.getD #[]) D
    else rawFromBank M q (coeffBank M q) D

private def weightedRows (raw : ℕ → ℕ → Box → Rows) (M k n : ℕ) (u d : Box) : Rows :=
  let P := entry (raw M k d)
  let step := mul u (ratio 1 (M+1))
  let diag := add (point 1) d
  rows k fun i j =>
    let p := P i j
    let s := add (sum (Finset.range (i+1)) (fun l => P (i-l) j))
      (sum (Finset.range (j+1)) (fun l => P i (j-l)))
    let v := sub s (mul diag p)
    weight (sub p (mul step v)) (n*M.choose i*M.choose j)

private def score (raw : ℕ → ℕ → Box → Rows) (M k K : ℕ) (u : Box) (d : ℕ → Box) : ℕ :=
  let terms := Array.ofFn fun n : Fin (K+1) => weightedRows raw M k n.val u (d n.val)
  let S := rows k fun i j => sum (Finset.Icc 1 K) (fun n => entry (terms[n]?.getD #[]) i j)
  let sign i j := if j%2=0 then entry S i j else neg (entry S i j)
  ∑ i : Fin k, ∑ j : Fin k, (absUnits
    (sub (mul (ratio 1 2) (add (sign i.val j.val) (sign j.val i.val)))
         (point (if i.val=j.val then 1 else 0))))^2

private def logUnits (n : ℕ) : ℕ :=
  (#[0,0,2977044471,4718503850,5954088943,6912483198,7695548322,8357620451,
    8931133415,9437007701,9889527670,10298881775,10672592794,11016373606][n]?).getD 0

private def knot (n : ℕ) : QBox :=
  ⟨(logUnits n:ℚ)/(2*(2^32:ℕ)), ((logUnits n:ℚ)+1)/(2*(2^32:ℕ))⟩

private def clipped (H b K j : ℕ) : QBox :=
  ⟨max ((j:ℚ)/H) (knot K).lo,
    min (((j:ℚ)+1)/H) (min (knot (K+1)).hi ((b:ℚ)/100))⟩

private def shift (I : QBox) (n : ℕ) : Box :=
  let D := if n=1 then point 0 else rnd (qmul (knot n) ⟨I.hi⁻¹,I.lo⁻¹⟩)
  ⟨D.lo,min D.hi (scale:ℤ)⟩

private def checkCell (raw : ℕ → ℕ → Box → Rows) (r b K H j : ℕ) : Bool :=
  let I := clipped H b K j
  decide (I.hi < I.lo) || (decide (0 < I.lo) && (List.range' 1 r).reverse.all (fun k =>
    decide (score raw (r+k-2) k K (rnd I) (shift I) < scale^2)))

private def checkTree (raw : ℕ → ℕ → Box → Rows) (r b K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,H,j => checkCell raw r b K H j
  | depth+1,H,j => checkCell raw r b K H j ||
      (checkTree raw r b K depth (2*H) (2*j) && checkTree raw r b K depth (2*H) (2*j+1))

/-- Arithmetic-only rank fragment with the same stated grid and depth.
Subsequent analytic integration must establish that it is the paired checker. -/
def checkChunk (r b K j len : ℕ) : Bool :=
  (List.range' j len).all (checkTree (makeRaw r) r b K 4 128)

end Nuttall.CenteredPure
