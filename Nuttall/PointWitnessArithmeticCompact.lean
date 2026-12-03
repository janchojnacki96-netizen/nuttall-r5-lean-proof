import Nuttall.PointWitnessArithmeticDecode

namespace Nuttall

/-! An executable proposal generator only. Its output is never trusted:
the same integer residual checker verifies the reconstructed triangular rows. -/
namespace PointWitnessArithmeticCompact

private abbrev Dyadic := ℤ × ℤ

private def rounded (p : ℕ) (z e : ℤ) : Dyadic :=
  if z=0 then (0,0) else
  let a := z.natAbs
  let k := a.log2+1-p
  if k=0 then (z,e) else
  let half := 1 <<< (k-1)
  let q := a >>> k
  let r := a % (2*half)
  let q' : ℤ := q + (if half < r ∨ (r=half ∧ q%2=1) then 1 else 0 : ℕ)
  (if z<0 then -q' else q',e+(k:ℤ))

private def mul (p : ℕ) (x y : Dyadic) : Dyadic :=
  rounded p (x.1*y.1) (x.2+y.2)

private def sub (p : ℕ) (x y : Dyadic) : Dyadic :=
  let e := min x.2 y.2
  rounded p ((x.1 <<< (x.2-e).toNat)-(y.1 <<< (y.2-e).toNat)) e

private def fixed (x : Dyadic) (k : ℤ) : ℤ :=
  let e := x.2+k
  if 0 ≤ e then x.1 <<< e.toNat else x.1 >>> (-e).toNat

private def next (p : ℕ) (alpha beta : Dyadic) (prev row : Array Dyadic) : Array Dyadic :=
  Array.ofFn fun j : Fin (row.size+1) =>
    let x := if j.val=0 then (0,0) else row[j.val-1]?.getD (0,0)
    let y := match row[j.val]? with
      | none => x
      | some a => sub p x (mul p alpha a)
    match prev[j.val]? with
    | none => y
    | some b => sub p y (mul p beta b)

private def rows (p : ℕ) : List String → Array Dyadic → Array Dyadic → Option (List (Array ℤ))
  | [], _, _ => some []
  | line::lines, prev, row => do
      match line.splitOn " ", lines with
      | [k], [] =>
        let k ← k.toInt?
        some [row.map (fun x => fixed x k)]
      | [k,a,ae,b,be], _ =>
        let k ← k.toInt?
        let a ← witnessArithmeticHexInteger a
        let ae ← ae.toInt?
        let b ← witnessArithmeticHexInteger b
        let be ← be.toInt?
        let tail ← rows p lines row (next p (a,ae) (b,be) prev row)
        some (row.map (fun x => fixed x k)::tail)
      | _, _ => none

def decode (raw : String) : Option PointWitnessArithmeticData := do
  let lines := (raw.splitOn "\n").filter (! ·.isEmpty)
  let header :: U :: R :: E :: _D :: rest := lines | none
  let [_m,r,d,f,_q,p] := header.splitOn " " | none
  let r ← r.toNat?
  let d ← d.toNat?
  let f ← f.toNat?
  let p ← p.toNat?
  let U ← witnessArithmeticHexInteger U
  let R ← witnessArithmeticHexInteger R
  let E ← witnessArithmeticHexInteger E
  let B ← (rest.take (2*r-1)).mapM witnessArithmeticHexInteger
  let C ← rows p (rest.drop (2*r-1)) #[] #[(1,0)]
  if r=d ∧ C.length=r ∧ B.length=2*r-1 ∧ 0≤U ∧ 0≤R ∧ 0≤E then
    some ⟨r,2^f,B.toArray,C.toArray,U.toNat,R.toNat,E.toNat⟩
  else none

end PointWitnessArithmeticCompact

end Nuttall
