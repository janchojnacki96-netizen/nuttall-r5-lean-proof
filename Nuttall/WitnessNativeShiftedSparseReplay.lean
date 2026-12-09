import Nuttall.WitnessNativePositiveVector
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open scoped BigOperators
open private witnessAddNodeRows from Nuttall.WitnessNativeNodeArraySum
open private witnessNativeShiftedRow_get from Nuttall.WitnessNativePositiveVector

private theorem witnessNativeAccumulatePrefix_size (node : ℕ → Array ℤ)
    (n count : ℕ) : (witnessNativeAccumulatePrefix node n count).size = count := by
  cases n with
  | zero => simp [witnessNativeAccumulatePrefix]
  | succ n =>
    unfold witnessNativeAccumulatePrefix
    rw [List.range_succ,List.foldl_append]
    change (witnessAddNodeRows count _ (node n)).size = _
    simp [witnessAddNodeRows]

private theorem witnessNativePropagate_zero_seed (num den : ℤ)
    (odd k : ℕ) : witnessNativePropagate num den 0 odd k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [witnessNativePropagate,ih]

private theorem witnessNativeShiftedNode_zero_masses (D den weight : ℤ)
    (j s : ℕ) : witnessNativeShiftedNode D den 0 0 weight j s = 0 := by
  by_cases hj : j=0
  · simp [witnessNativeShiftedNode,hj]
  · simp [witnessNativeShiftedNode,hj,witnessNativeNodeFromSeeds,
      witnessNativePropagate_zero_seed]

/-- Respect exactly the native arithmetic (including all rounding stages)
while skipping mesh nodes whose two input masses are literally zero. -/
def witnessNativeShiftedVectorPrefix (D den : ℤ) (n count center : ℕ)
    (mass weight : Array ℤ) : Array ℤ :=
  witnessNativeAccumulatePrefix
    (fun j => witnessNativeShiftedRow D den (mass[center+j]?.getD 0)
      (mass[max center j-min center j]?.getD 0) (weight[j]?.getD 0) j count)
    n count

theorem witnessNativeShiftedVectorPrefix_eq (D den : ℤ) (N n count center : ℕ)
    (mass weight : Array ℤ) (hn : n≤N/2)
    (hzero : ∀ j, n≤j → j<N/2 →
      mass[center+j]?.getD 0 = 0 ∧ mass[max center j-min center j]?.getD 0 = 0) :
    witnessNativeShiftedVectorPrefix D den n count center mass weight =
      witnessNativeShiftedVector D den N count center mass weight := by
  let node (j : ℕ) := witnessNativeShiftedRow D den (mass[center+j]?.getD 0)
    (mass[max center j-min center j]?.getD 0) (weight[j]?.getD 0) j count
  change witnessNativeAccumulatePrefix node n count =
    witnessNativeAccumulatePrefix node (N/2) count
  have H := witnessNativeAccumulatePrefix_size node n count
  have H' := witnessNativeAccumulatePrefix_size node (N/2) count
  apply Array.ext (H.trans H'.symm)
  intro s hs hs'
  have hc : s < count := H ▸ hs
  have ht : (witnessNativeAccumulatePrefix node n count)[s]?.getD 0 =
      (witnessNativeAccumulatePrefix node (N/2) count)[s]?.getD 0 := by
    rw [witnessNativeAccumulatePrefix_get _ _ _ _ hc,
      witnessNativeAccumulatePrefix_get _ _ _ _ hc]
    apply Finset.sum_subset (Finset.range_mono hn)
    intro j hj hj'
    have hz := hzero j (by
      have hh : ¬ j<n := fun h => hj' (Finset.mem_range.mpr h)
      omega) (Finset.mem_range.mp hj)
    dsimp [node]
    rw [witnessNativeShiftedRow_get _ _ _ _ _ _ _ _ hc,hz.1,hz.2,
      witnessNativeShiftedNode_zero_masses]
  simpa only [Array.getElem?_eq_getElem hs,Array.getElem?_eq_getElem hs',
    Option.getD_some] using ht

#print axioms witnessNativeShiftedVectorPrefix_eq

end Nuttall
