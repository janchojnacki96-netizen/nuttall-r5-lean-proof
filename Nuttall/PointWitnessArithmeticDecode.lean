import Nuttall.PointWitnessArithmeticData

namespace Nuttall

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat-'0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (10+c.toNat-'a'.toNat)
  else none

private def hexNat (s : List Char) : Option Nat :=
  if s.isEmpty then none else
    s.foldlM (fun a c => (hexDigit c).map (fun d => 16*a+d)) 0

def witnessArithmeticHexInteger (s : String) : Option ℤ :=
  match s.toList with
  | '-'::cs => (hexNat cs).map fun n => -(n:ℤ)
  | cs => (hexNat cs).map Int.ofNat


end Nuttall
