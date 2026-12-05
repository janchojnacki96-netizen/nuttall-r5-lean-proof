import Nuttall.SignedRadixDecodeArray
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

namespace Nuttall

open private signedRadixDecodeList from Nuttall.SignedRadixDecodeArray

private theorem dyadicBase_cast (b : ℕ) :
    (((2:ℕ)^(b+1):ℕ):ℤ) = 2*((2:ℕ)^b:ℕ) := by
  simp only [pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Pack into a power-of-two radix using bit shifts rather than a general
large-integer multiplication at every coefficient. -/
def signedRadixPackDyadic (b : ℕ) : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 0
  | n+1,f => f 0 + (signedRadixPackDyadic b n (fun i => f (i+1)) <<< (b+1))

theorem signedRadixPackDyadic_eq (b n : ℕ) (f : ℕ → ℤ) :
    signedRadixPackDyadic b n f = signedRadixPack (2*((2:ℕ)^b:ℕ)) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [signedRadixPackDyadic,signedRadixPack,Int.shiftLeft_eq',dyadicBase_cast,ih,mul_comm]

private def signedRadixDecodeDyadicList (b : ℕ) : ℕ → ℤ → List ℤ
  | 0,_ => []
  | n+1,z =>
    let half := ((2:ℕ)^b:ℕ)
    let u := z+half
    let q := u >>> (b+1)
    (u-(q <<< (b+1))-half) :: signedRadixDecodeDyadicList b n q

private theorem signedRadixDecodeDyadicList_eq (b n : ℕ) (z : ℤ) :
    signedRadixDecodeDyadicList b n z = signedRadixDecodeList ((2:ℕ)^b) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    let half : ℤ := ((2:ℕ)^b:ℕ)
    let u : ℤ := z+half
    have hq : u >>> (b+1) = u/(2*half) := by
      rw [Int.shiftRight_eq_div_pow,dyadicBase_cast]
    have hd : u-((u >>> (b+1)) <<< (b+1)) = u%(2*half) := by
      rw [Int.shiftLeft_eq',dyadicBase_cast,hq]
      change u-u/(2*half)*(2*half) = u%(2*half)
      have h := Int.ediv_mul_add_emod u (2*half)
      omega
    change (u-((u >>> (b+1)) <<< (b+1))-half) ::
        signedRadixDecodeDyadicList b n (u >>> (b+1)) =
      (u%(2*half)-half) :: signedRadixDecodeList (2^b) n (u/(2*half))
    rw [hd,hq,ih]

/-- Decode balanced dyadic digits with exact shifts; the theorem below
links every computed array to the proof-oriented division decoder. -/
def signedRadixDecodeDyadicArray (b n : ℕ) (z : ℤ) : Array ℤ :=
  (signedRadixDecodeDyadicList b n z).toArray

theorem signedRadixDecodeDyadicArray_eq (b n : ℕ) (z : ℤ) :
    signedRadixDecodeDyadicArray b n z = signedRadixDecodeArray (2^b) n z := by
  rw [signedRadixDecodeDyadicArray,signedRadixDecodeArray,signedRadixDecodeDyadicList_eq]

#print axioms signedRadixPackDyadic_eq
#print axioms signedRadixDecodeDyadicArray_eq

end Nuttall
