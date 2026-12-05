import Nuttall.WitnessNativeNodePrefix

namespace Nuttall

private theorem witnessNativePropagatePrefix_get
    (num den seed : ℤ) (odd n k : ℕ) (hk : k<n) :
    (witnessNativePropagatePrefix num den seed odd n)[k]?.getD 0 =
      witnessNativePropagate num den seed odd k := by
  rw [witnessNativePropagatePrefix_eq]
  have H : k < ((List.range n).map (witnessNativePropagate num den seed odd)).length := by simpa
  rw [Array.getElem?_eq_getElem (by simpa using H)]
  simp

/-- Linear-time row of all requested coefficients for a single node.
Combining two parity prefixes avoids repeatedly recomputing factorial
propagation from the initial seed. -/
def witnessNativeRowFromSeeds (j count : ℕ) (num den e o : ℤ) : Array ℤ :=
  if j=0 then
    Array.ofFn (fun s : Fin count => if s.val=0 then e/2 else 0)
  else
    let es := witnessNativePropagatePrefix num den e 0 ((count+1)/2)
    let os := witnessNativePropagatePrefix num den o 1 (count/2)
    Array.ofFn (fun s : Fin count =>
      if s.val%2=0 then es[s.val/2]?.getD 0 else os[s.val/2]?.getD 0)

theorem witnessNativeRowFromSeeds_size (j count : ℕ) (num den e o : ℤ) :
    (witnessNativeRowFromSeeds j count num den e o).size=count := by
  by_cases hj : j=0 <;> simp [witnessNativeRowFromSeeds,hj]

theorem witnessNativeRowFromSeeds_get (j count s : ℕ) (num den e o : ℤ) (hs : s<count) :
    (witnessNativeRowFromSeeds j count num den e o)[s]?.getD 0 =
      witnessNativeNodeFromSeeds j num den e o s := by
  by_cases hj : j=0
  · rw [witnessNativeRowFromSeeds,if_pos hj,witnessNativeNodeFromSeeds,if_pos hj]
    rw [Array.getElem?_eq_getElem (by simpa using hs)]
    simp
  · rw [witnessNativeRowFromSeeds,if_neg hj,witnessNativeNodeFromSeeds,if_neg hj]
    rw [Array.getElem?_eq_getElem (by simpa using hs)]
    simp only [Array.getElem_ofFn,Option.getD_some]
    split_ifs with h
    · exact witnessNativePropagatePrefix_get num den e 0 _ _ (by omega)
    · exact witnessNativePropagatePrefix_get num den o 1 _ _ (by omega)

#print axioms witnessNativeRowFromSeeds_get

end Nuttall
