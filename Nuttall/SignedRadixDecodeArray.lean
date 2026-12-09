import Nuttall.SignedRadixPacking

namespace Nuttall

private def signedRadixDecodeList (half : ℕ) : ℕ → ℤ → List ℤ
  | 0,_ => []
  | n+1,z =>
    let u := z+(half:ℤ)
    let b := 2*(half:ℤ)
    (u%b-(half:ℤ)) :: signedRadixDecodeList half n (u/b)

private theorem signedRadixDecodeList_length (B n : ℕ) (z : ℤ) :
    (signedRadixDecodeList B n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [signedRadixDecodeList,ih]

private theorem signedRadixDecodeList_getD (B n : ℕ) (z : ℤ) {i : ℕ} (hi : i<n) :
    (signedRadixDecodeList B n z)[i]?.getD 0 = signedRadixRead B i z := by
  induction n generalizing z i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (signedRadixDecodeList B n ((z+(B:ℤ))/(2*(B:ℤ))))[i]?.getD 0 = _
      rw [ih _ (by omega),signedRadixRead]

/-- Decode all requested digits in a single traversal. -/
def signedRadixDecodeArray (half n : ℕ) (z : ℤ) : Array ℤ :=
  (signedRadixDecodeList half n z).toArray

theorem signedRadixDecodeArray_getD (B n : ℕ) (z : ℤ) {i : ℕ} (hi : i<n) :
    (signedRadixDecodeArray B n z)[i]?.getD 0 = signedRadixRead B i z := by
  simp only [signedRadixDecodeArray,List.getElem?_toArray]
  exact signedRadixDecodeList_getD B n z hi

#print axioms signedRadixDecodeArray_getD

end Nuttall
