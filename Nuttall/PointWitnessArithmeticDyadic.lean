import Nuttall.PointWitnessArithmeticCheck
import Nuttall.SignedRadixDyadic
import Batteries.Tactic.OpenPrivate

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators
open private checkProduct from Nuttall.PointWitnessArithmeticCheck
open private flipRow from Nuttall.PointWitnessArithmeticProduct

private def packedRowsDyadic (d : PointWitnessArithmeticData) (b : ℕ) : Array (Array ℤ) :=
  let v := signedRadixPackDyadic b (2*d.dimension-1) d.hankelCoeff
  Array.ofFn fun i : Fin d.dimension =>
    signedRadixDecodeDyadicArray b (3*d.dimension-2)
      (signedRadixPackDyadic b d.dimension (flipRow d i) * v)

theorem packedRowsDyadic_eq (d : PointWitnessArithmeticData) (b : ℕ) :
    d.packedRowsDyadic b = d.packedRows (2^b) := by
  simp only [packedRowsDyadic,packedRows,signedRadixPackDyadic_eq,signedRadixDecodeDyadicArray_eq]

/-- The guarded integer test, using fast exact dyadic shifts inside the
evaluation, has precisely the same Boolean result as the reference test. -/
def checkPackedDyadic (d : PointWitnessArithmeticData) (b V firstIncorrect : ℕ) : Bool :=
  decide (d.rowBound*V < 2^b) &&
  (List.range (2*d.dimension-1)).all (fun j => decide (|d.hankelCoeff j| ≤ (V:ℤ))) &&
  (List.finRange d.dimension).all (fun i =>
    decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ))) &&
  (let rows := d.packedRowsDyadic b; checkProduct d (d.packedEntry rows) firstIncorrect)

theorem checkPackedDyadic_eq (d : PointWitnessArithmeticData) (b V q : ℕ) :
    d.checkPackedDyadic b V q = d.checkPacked (2^b) V q := by
  simp only [checkPackedDyadic,checkPacked,packedRowsDyadic_eq]

theorem check_of_checkPackedDyadic (d : PointWitnessArithmeticData) {b V q : ℕ}
    (h : d.checkPackedDyadic b V q = true) : d.check q = true :=
  d.check_of_checkPacked ((d.checkPackedDyadic_eq b V q).symm.trans h)

#print axioms checkPackedDyadic_eq
#print axioms check_of_checkPackedDyadic

end Nuttall.PointWitnessArithmeticData
