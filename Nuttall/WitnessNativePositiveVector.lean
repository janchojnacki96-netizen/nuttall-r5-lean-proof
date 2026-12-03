import Nuttall.WitnessNativeNodeRow
import Nuttall.WitnessNativeNodeArraySum

namespace Nuttall

def witnessNativeOriginRow (D den mass weight : ℤ) (j count : ℕ) : Array ℤ :=
  let num : ℤ := 3*(j:ℤ)
  let odd := (((mass*weight)/D)*num).tdiv den
  witnessNativeRowFromSeeds j count num den mass odd

def witnessNativeShiftedRow (D den pos neg weight : ℤ) (j count : ℕ) : Array ℤ :=
  if j=0 then witnessNativeRowFromSeeds j count 0 den pos 0
  else
    let num : ℤ := 3*(j:ℤ)
    let plus := pos*(D+weight)/(2*D)
    let minus := neg*(D-weight)/(2*D)
    witnessNativeRowFromSeeds j count num den (plus+minus) (((plus-minus)*num).tdiv den)

private theorem witnessNativeOriginRow_get (D den mass weight : ℤ) (j count s : ℕ)
    (hs : s<count) :
    (witnessNativeOriginRow D den mass weight j count)[s]?.getD 0 =
      witnessNativeOriginNode D den mass weight j s := by
  exact witnessNativeRowFromSeeds_get _ _ _ _ _ _ _ hs

private theorem witnessNativeShiftedRow_get (D den pos neg weight : ℤ) (j count s : ℕ)
    (hs : s<count) :
    (witnessNativeShiftedRow D den pos neg weight j count)[s]?.getD 0 =
      witnessNativeShiftedNode D den pos neg weight j s := by
  by_cases hj : j=0
  · rw [witnessNativeShiftedRow,if_pos hj,witnessNativeShiftedNode,if_pos hj,
      witnessNativeRowFromSeeds_get _ _ _ _ _ _ _ hs,witnessNativeNodeFromSeeds,if_pos hj]
  · rw [witnessNativeShiftedRow,if_neg hj,witnessNativeShiftedNode,if_neg hj,
      witnessNativeRowFromSeeds_get _ _ _ _ _ _ _ hs]

/-- Executable origin mesh accumulation from integer data. To certify
a result, the proposed masses and weights still require enclosures. -/
def witnessNativeOriginVector (D den : ℤ) (N count : ℕ) (mass weight : Array ℤ) : Array ℤ :=
  witnessNativeAccumulatePrefix
    (fun j => witnessNativeOriginRow D den (mass[j]?.getD 0) (weight[j]?.getD 0) j count)
    (N/2) count

def witnessNativeShiftedVector (D den : ℤ) (N count center : ℕ)
    (mass weight : Array ℤ) : Array ℤ :=
  witnessNativeAccumulatePrefix
    (fun j => witnessNativeShiftedRow D den (mass[center+j]?.getD 0)
      (mass[max center j-min center j]?.getD 0) (weight[j]?.getD 0) j count)
    (N/2) count

theorem witnessNativeOriginVector_eq_sum (D den : ℤ) (N count s : ℕ) (mass weight : Array ℤ)
    (hs : s<count) :
    (witnessNativeOriginVector D den N count mass weight)[s]?.getD 0 =
      witnessNativePositiveSum N s
        (fun j k => witnessNativeOriginNode D den (mass[j]?.getD 0) (weight[j]?.getD 0) j k) := by
  unfold witnessNativeOriginVector
  exact witnessNativeAccumulate_eq_sum N count s hs
    (fun j _ => witnessNativeOriginRow_get _ _ _ _ j count s hs)

theorem witnessNativeShiftedVector_eq_sum (D den : ℤ) (N count center s : ℕ)
    (mass weight : Array ℤ) (hs : s<count) :
    (witnessNativeShiftedVector D den N count center mass weight)[s]?.getD 0 =
      witnessNativePositiveSum N s
        (fun j k => witnessNativeShiftedNode D den (mass[center+j]?.getD 0)
          (mass[max center j-min center j]?.getD 0) (weight[j]?.getD 0) j k) := by
  unfold witnessNativeShiftedVector
  exact witnessNativeAccumulate_eq_sum N count s hs
    (fun j _ => witnessNativeShiftedRow_get _ _ _ _ _ j count s hs)

#print axioms witnessNativeOriginVector_eq_sum
#print axioms witnessNativeShiftedVector_eq_sum

end Nuttall
