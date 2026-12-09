import Nuttall.PointWitnessArithmeticDyadic
import Batteries.Tactic.OpenPrivate

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators
open private flipRow from Nuttall.PointWitnessArithmeticProduct
open private packedRowsDyadic from Nuttall.PointWitnessArithmeticDyadic
open private checkProduct from Nuttall.PointWitnessArithmeticCheck

private def packedHankel (d : PointWitnessArithmeticData) (b : ℕ) : ℤ :=
  signedRadixPackDyadic b (2*d.dimension-1) d.hankelCoeff

private def dyadicProductRow (d : PointWitnessArithmeticData) (b : ℕ) (H : ℤ)
    (i : Fin d.dimension) : Array ℤ :=
  signedRadixDecodeDyadicArray b (3*d.dimension-2)
    (signedRadixPackDyadic b d.dimension (flipRow d i) * H)

private def dyadicRowCheck (d : PointWitnessArithmeticData) (b q : ℕ) (H : ℤ)
    (i : Fin d.dimension) : Bool :=
  let row := d.dyadicProductRow b H i
  let P (j : Fin d.dimension) := (row[d.dimension-1+j.val]?).getD 0
  decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ)) &&
    ((List.finRange d.dimension).all fun j =>
      if j < i then decide (|P j| ≤ (d.residualBound:ℤ)) else true) &&
    decide ((d.dimension:ℤ)*
      ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) < |P i*d.c i i|) &&
    decide ((0 < P i*d.c i i) ↔ ((i.val%2=0) ↔ (i.val+1≠q)))

/-- The arithmetic guard is shared by all row chunks. It involves no
large product and ensures that coefficient extraction does not carry. -/
def dyadicRowsGuard (d : PointWitnessArithmeticData) (b V : ℕ) : Bool :=
  decide (d.rowBound*V < 2^b) &&
    (List.range (2*d.dimension-1)).all (fun j => decide (|d.hankelCoeff j| ≤ (V:ℤ))) &&
    (List.finRange d.dimension).all
      (fun i => decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ))) &&
    decide (0 < d.scale)

/-- Replay a contiguous block of rows without computing the other
products. The packed Hankel factor is shared within the block. -/
def dyadicRowsChunk (d : PointWitnessArithmeticData) (b q first count : ℕ) : Bool :=
  let H := d.packedHankel b
  (List.range' first count).all (fun i =>
    if h : i < d.dimension then d.dyadicRowCheck b q H ⟨i,h⟩ else false)

private theorem dyadicRowEntry_eq_packedEntry (d : PointWitnessArithmeticData) (b : ℕ)
    (i j : Fin d.dimension) :
    ((d.dyadicProductRow b (d.packedHankel b) i)[d.dimension-1+j.val]?).getD 0 =
      d.packedEntry (packedRowsDyadic d b) i j := by
  simp only [dyadicProductRow,packedHankel,packedEntry,packedRowsDyadic,
    Array.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

/-- Independently checked row chunks imply the complete exact residual
test when the finite blocks cover every row. -/
theorem check_of_dyadicRowsChunks (d : PointWitnessArithmeticData)
    {b V q : ℕ} (hG : d.dyadicRowsGuard b V = true) (blocks : List (ℕ × ℕ))
    (hcover : ∀ i : Fin d.dimension, ∃ p ∈ blocks, p.1 ≤ i.val ∧ i.val < p.1+p.2)
    (hC : ∀ p ∈ blocks, d.dyadicRowsChunk b q p.1 p.2 = true) :
    d.check q = true := by
  apply d.check_of_checkPackedDyadic (b:=b) (V:=V)
  simp only [dyadicRowsGuard,Bool.and_eq_true] at hG
  obtain ⟨⟨⟨hhalf,hV⟩,hrows⟩,hscale⟩ := hG
  have H (i : Fin d.dimension) : d.dyadicRowCheck b q (d.packedHankel b) i = true := by
    obtain ⟨p,hp,ha,hb⟩ := hcover i
    have hi : i.val ∈ List.range' p.1 p.2 := by rw [List.mem_range'_1]; omega
    have H := List.all_eq_true.mp (hC p hp) i.val hi
    simpa only [dyadicRowsChunk,dite_eq_left i.isLt,Fin.eta] using H
  simp only [checkPackedDyadic,Bool.and_eq_true]
  refine ⟨⟨⟨hhalf,hV⟩,hrows⟩,?_⟩
  simp only [checkProduct,Bool.and_eq_true]
  refine ⟨hscale,List.all_eq_true.mpr (fun i _ => ?_)⟩
  simpa only [dyadicRowCheck,dyadicRowEntry_eq_packedEntry] using H i

#print axioms check_of_dyadicRowsChunks

end Nuttall.PointWitnessArithmeticData
