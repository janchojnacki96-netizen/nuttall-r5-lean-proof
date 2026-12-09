import Nuttall.PointWitnessDyadicTrimProduct
import Nuttall.PointWitnessDyadicRows
import Batteries.Tactic.OpenPrivate

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators
open private dyadicRowCheck packedHankel dyadicProductRow dyadicRowEntry_eq_packedEntry
  from Nuttall.PointWitnessDyadicRows
open private packedRowsDyadic from Nuttall.PointWitnessArithmeticDyadic

private def dyadicRowCheckTrim (d : PointWitnessArithmeticData) (b q : ℕ)
    (i : Fin d.dimension) : Bool :=
  let row := d.dyadicTrimProduct b i
  let P (j : Fin d.dimension) := (row[j.val]?).getD 0
  decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ)) &&
    ((List.finRange d.dimension).all fun j =>
      if j < i then decide (|P j| ≤ (d.residualBound:ℤ)) else true) &&
    decide ((d.dimension:ℤ)*
      ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) < |P i*d.c i i|) &&
    decide ((0 < P i * d.c i i) ↔ ((i.val%2=0) ↔ (i.val+1≠q)))

/-- For row i only i+1 reversed coefficients and 2i+1 Hankel entries
can affect the matrix entries the residual test uses. -/
def dyadicRowsChunkTrim (d : PointWitnessArithmeticData) (b q first count : ℕ) : Bool :=
  (List.range' first count).all (fun i =>
    if h : i < d.dimension then d.dyadicRowCheckTrim b q ⟨i,h⟩ else false)

private theorem dyadicRowCheckTrim_eq (d : PointWitnessArithmeticData) {b V q : ℕ}
    (hG : d.dyadicRowsGuard b V = true) (i : Fin d.dimension) :
    d.dyadicRowCheckTrim b q i = dyadicRowCheck d b q (packedHankel d b) i := by
  simp only [dyadicRowsGuard,Bool.and_eq_true,decide_eq_true_eq] at hG
  obtain ⟨⟨⟨hhalf,hV⟩,hrows⟩,_⟩ := hG
  have hr (k : Fin d.dimension) : (∑ j : Fin d.dimension, |d.c k j|) ≤ (d.rowBound:ℤ) :=
    of_decide_eq_true (List.all_eq_true.mp hrows k (List.mem_finRange k))
  have hv (l : ℕ) (hl : l < 2*d.dimension-1) : |d.hankelCoeff l| ≤ (V:ℤ) :=
    of_decide_eq_true (List.all_eq_true.mp hV l (List.mem_range.mpr hl))
  have H (j : Fin d.dimension) (hj : j ≤ i) :
      ((d.dyadicTrimProduct b i)[j.val]?).getD 0 =
        ((dyadicProductRow d b (packedHankel d b) i)[d.dimension-1+j.val]?).getD 0 := by
    rw [dyadicTrimProduct_getD d hhalf hr hv i j hj, dyadicRowEntry_eq_packedEntry,
      packedRowsDyadic_eq, packedRows_entry_eq d hhalf hr hv]
  have HE :
      ((List.finRange d.dimension).all fun j =>
        if j < i then decide (|(d.dyadicTrimProduct b i)[j.val]?.getD 0| ≤ (d.residualBound:ℤ))
        else true) =
      ((List.finRange d.dimension).all fun j =>
        if j < i then
          decide (|(dyadicProductRow d b (packedHankel d b) i)[d.dimension-1+j.val]?.getD 0|
            ≤ (d.residualBound:ℤ))
        else true) := by
    apply List.all_congr rfl
    intro j
    by_cases hj : j < i
    · simp only [ite_eq_left hj, H j hj.le]
    · simp only [ite_eq_right hj]
  simp only [dyadicRowCheckTrim,dyadicRowCheck,HE,H i le_rfl]

theorem dyadicRowsChunkTrim_eq (d : PointWitnessArithmeticData) {b V : ℕ}
    (hG : d.dyadicRowsGuard b V = true) (q first count : ℕ) :
    d.dyadicRowsChunkTrim b q first count = d.dyadicRowsChunk b q first count := by
  unfold dyadicRowsChunkTrim dyadicRowsChunk
  apply List.all_congr rfl
  intro i
  by_cases hi : i < d.dimension
  · simp only [dite_eq_left hi,dyadicRowCheckTrim_eq d hG]
  · simp only [dite_eq_right hi]

#print axioms dyadicRowsChunkTrim_eq

end Nuttall.PointWitnessArithmeticData
