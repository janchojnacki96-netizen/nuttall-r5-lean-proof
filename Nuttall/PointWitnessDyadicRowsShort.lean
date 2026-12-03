import Nuttall.PointWitnessDyadicRows
import Nuttall.SignedRadixDyadicSkip
import Batteries.Tactic.OpenPrivate

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators
open private flipRow from Nuttall.PointWitnessArithmeticProduct
open private packedHankel dyadicProductRow dyadicRowCheck from Nuttall.PointWitnessDyadicRows

private def dyadicProductRowShort (d : PointWitnessArithmeticData) (b : ℕ) (H : ℤ)
    (i : Fin d.dimension) : Array ℤ :=
  signedRadixDecodeDyadicArray b d.dimension
    (signedRadixDyadicSkip b (d.dimension-1)
      (signedRadixPackDyadic b d.dimension (flipRow d i) * H))

theorem dyadicProductRowShort_getD (d : PointWitnessArithmeticData) (b : ℕ) (H : ℤ)
    (i j : Fin d.dimension) :
    ((d.dyadicProductRowShort b H i)[j.val]?).getD 0 =
      ((dyadicProductRow d b H i)[d.dimension-1+j.val]?).getD 0 := by
  have hj : d.dimension-1+j.val < 3*d.dimension-2 := by have := j.isLt; omega
  unfold dyadicProductRowShort dyadicProductRow
  rw [signedRadixDecodeDyadicSuffix_getD _ _ _ _ j.isLt,
    signedRadixDecodeDyadicArray_eq,signedRadixDecodeArray_getD _ _ _ hj]

private def dyadicRowCheckShort (d : PointWitnessArithmeticData) (b q : ℕ) (H : ℤ)
    (i : Fin d.dimension) : Bool :=
  let row := d.dyadicProductRowShort b H i
  let P (j : Fin d.dimension) := (row[j.val]?).getD 0
  decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ)) &&
    ((List.finRange d.dimension).all fun j =>
      if j < i then decide (|P j| ≤ (d.residualBound:ℤ)) else true) &&
    decide ((d.dimension:ℤ)*
      ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) < |P i*d.c i i|) &&
    decide ((0 < P i * d.c i i) ↔ ((i.val%2=0) ↔ (i.val+1≠q)))

/-- Same exact row-block test, skipping all low digits no matrix entry
uses. The verified equality below permits mixing both kinds of chunks. -/
def dyadicRowsChunkShort (d : PointWitnessArithmeticData) (b q first count : ℕ) : Bool :=
  let H := packedHankel d b
  (List.range' first count).all (fun i =>
    if h : i < d.dimension then d.dyadicRowCheckShort b q H ⟨i,h⟩ else false)

theorem dyadicRowsChunkShort_eq (d : PointWitnessArithmeticData) (b q first count : ℕ) :
    d.dyadicRowsChunkShort b q first count = d.dyadicRowsChunk b q first count := by
  unfold dyadicRowsChunkShort dyadicRowsChunk
  apply List.all_congr rfl
  intro i
  by_cases hi : i < d.dimension
  · have H := dyadicProductRowShort_getD d b (packedHankel d b) ⟨i,hi⟩ ⟨i,hi⟩
    dsimp only [Fin.val_mk] at H
    simp only [dite_eq_left hi, dyadicRowCheckShort, dyadicRowCheck,
      dyadicProductRowShort_getD, H]
  · simp only [dite_eq_right hi]

#print axioms dyadicRowsChunkShort_eq

end Nuttall.PointWitnessArithmeticData
