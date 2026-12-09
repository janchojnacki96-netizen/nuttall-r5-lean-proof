import Nuttall.SignedRadixDyadic
import Mathlib.Tactic.Positivity

namespace Nuttall

private def dyadicHalf (b : ℕ) : ℤ := ((2:ℕ)^b:ℕ)
private def dyadicBias (b m : ℕ) : ℤ := signedRadixPackDyadic b m (fun _ => dyadicHalf b)

/-- Skip a low-order prefix of balanced digits with one arithmetic shift. -/
def signedRadixDyadicSkip (b m : ℕ) (z : ℤ) : ℤ :=
  (z+dyadicBias b m) >>> ((b+1)*m)

private theorem dyadicBase_cast (b : ℕ) :
    (((2:ℕ)^(b+1):ℕ):ℤ) = 2*dyadicHalf b := by
  simp only [dyadicHalf,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem signedRadixDyadicSkip_eq_div (b m : ℕ) (z : ℤ) :
    signedRadixDyadicSkip b m z = (z+dyadicBias b m)/(2*dyadicHalf b)^m := by
  rw [signedRadixDyadicSkip,Int.shiftRight_eq_div_pow,pow_mul,Nat.cast_pow,dyadicBase_cast]

private theorem dyadicBias_succ (b m : ℕ) :
    dyadicBias b (m+1) = dyadicHalf b+(2*dyadicHalf b)*dyadicBias b m := by
  unfold dyadicBias
  rw [signedRadixPackDyadic,Int.shiftLeft_eq',dyadicBase_cast,mul_comm]

private theorem signedRadixDyadicSkip_succ (b m : ℕ) (z : ℤ) :
    signedRadixDyadicSkip b (m+1) z =
      signedRadixDyadicSkip b m ((z+dyadicHalf b)/(2*dyadicHalf b)) := by
  let B : ℤ := 2*dyadicHalf b
  have hB : 0 < B := by dsimp [B,dyadicHalf]; positivity
  rw [signedRadixDyadicSkip_eq_div,signedRadixDyadicSkip_eq_div,dyadicBias_succ]
  change (z+(dyadicHalf b+B*dyadicBias b m))/B^(m+1) =
    ((z+dyadicHalf b)/B+dyadicBias b m)/B^m
  rw [pow_succ',← Int.ediv_ediv_of_nonneg hB.le]
  congr 1
  rw [← add_assoc,mul_comm B,Int.add_mul_ediv_right _ _ hB.ne']

theorem signedRadixRead_dyadicSkip (b m j : ℕ) (z : ℤ) :
    signedRadixRead (2^b) j (signedRadixDyadicSkip b m z) =
      signedRadixRead (2^b) (m+j) z := by
  induction m generalizing z with
  | zero => simp [signedRadixDyadicSkip,dyadicBias,signedRadixPackDyadic]
  | succ m ih =>
    rw [signedRadixDyadicSkip_succ,ih]
    rw [show m+1+j = (m+j)+1 by omega,signedRadixRead]
    rfl

/-- Each digit of a decoded dyadic suffix has the identical value to its
corresponding digit in the full signed radix expansion. -/
theorem signedRadixDecodeDyadicSuffix_getD
    (b offset len : ℕ) (z : ℤ) {j : ℕ} (hj : j<len) :
    (signedRadixDecodeDyadicArray b len (signedRadixDyadicSkip b offset z))[j]?.getD 0 =
      signedRadixRead (2^b) (offset+j) z := by
  rw [signedRadixDecodeDyadicArray_eq,signedRadixDecodeArray_getD _ _ _ hj,
    signedRadixRead_dyadicSkip]

#print axioms signedRadixDecodeDyadicSuffix_getD

end Nuttall
