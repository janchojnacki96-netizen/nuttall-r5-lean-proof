import Nuttall.WitnessNativeNodeAccumulator

namespace Nuttall

open scoped BigOperators

private def witnessAddNodeRows (count : ℕ) (a b : Array ℤ) : Array ℤ :=
  Array.ofFn (fun s : Fin count => a[s.val]?.getD 0 + b[s.val]?.getD 0)

private theorem witnessAddNodeRows_get (a b : Array ℤ) {count s : ℕ} (hs : s<count) :
    (witnessAddNodeRows count a b)[s]?.getD 0 = a[s]?.getD 0 + b[s]?.getD 0 := by
  unfold witnessAddNodeRows
  rw [Array.getElem?_eq_getElem (by simpa using hs)]
  simp

/-- A single pass through the nodes accumulates all the coefficients
at once; coefficients outside a supplied row default to zero. -/
def witnessNativeAccumulatePrefix (node : ℕ → Array ℤ) (n count : ℕ) : Array ℤ :=
  (List.range n).foldl (fun acc j => witnessAddNodeRows count acc (node j))
    (Array.replicate count 0)

theorem witnessNativeAccumulatePrefix_get (node : ℕ → Array ℤ)
    (n count s : ℕ) (hs : s<count) :
    (witnessNativeAccumulatePrefix node n count)[s]?.getD 0 =
      ∑ j ∈ Finset.range n, (node j)[s]?.getD 0 := by
  induction n with
  | zero =>
    simp [witnessNativeAccumulatePrefix,hs]
  | succ n ih =>
    unfold witnessNativeAccumulatePrefix at ih ⊢
    rw [List.range_succ,List.foldl_append]
    change (witnessAddNodeRows count _ (node n))[s]?.getD 0 = _
    rw [witnessAddNodeRows_get _ _ hs,ih,Finset.sum_range_succ]

/-- Pointwise compatibility with the original finite sum when the
producer gives the mathematically specified value at each node. -/
theorem witnessNativeAccumulate_eq_sum {node : ℕ → Array ℤ} {val : ℕ → ℕ → ℤ}
    (N count s : ℕ) (hs : s<count)
    (hnode : ∀ j<N/2, (node j)[s]?.getD 0 = val j s) :
    (witnessNativeAccumulatePrefix node (N/2) count)[s]?.getD 0 =
      witnessNativePositiveSum N s val := by
  rw [witnessNativeAccumulatePrefix_get _ _ _ _ hs,witnessNativePositiveSum]
  exact Finset.sum_congr rfl fun j hj => hnode j (Finset.mem_range.mp hj)

#print axioms witnessNativeAccumulate_eq_sum

end Nuttall
