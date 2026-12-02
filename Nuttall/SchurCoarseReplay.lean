import Nuttall.SchurScoreSums
import Nuttall.SchurIntegerTest
import Nuttall.SchurCouplingBin
import Nuttall.ShiftParityCorrectedTable
import Nuttall.ShiftParityLogWindows
import Nuttall.FiniteScalarRowCertificate

namespace Nuttall

open ScalarNormParameters (D H)
open ScalarRankBlock (scalarLogBin logScale weightUnits)

structure SchurBinUnits where
  opposite : ℕ
  sameOther : ℕ
  coupling : ℕ
  correctionRoot : ℕ
  diagonal : ℕ

def schurBinUnits (R j : ℕ) : SchurBinUnits :=
  let L := 2*(R-1)
  ⟨parityLayerNormUnits D H j L 2 24,
   parityLayerNormUnits D H j L 4 24,
   schurCouplingBinUnits D H j L 24,
   parityCorrectionRoot D H j,
   schurCeilUnits D ((parityGaussianCachedUnit (parityLayerBinIndex H j L 0):ℚ)/parityGaussianScale)⟩

def schurCoarseCache (R : ℕ) : Array SchurBinUnits :=
  Array.ofFn fun j : Fin H => schurBinUnits R j.val

private def schurEmptyBin : SchurBinUnits := ⟨0,0,0,0,0⟩

theorem schurCoarseCache_get {R j : ℕ} (hj : j < H) :
    (schurCoarseCache R)[j]?.getD schurEmptyBin = schurBinUnits R j := by
  simp [schurCoarseCache,hj]

def schurIndexLo (vHi n : ℕ) : ℕ := H*scalarLogBin n/vHi
def schurIndexHi (vLo n : ℕ) : ℕ := min (H-1) (H*(scalarLogBin n+1)/vLo)

def schurBinWindowSup (t : Array SchurBinUnits) (vLo vHi : ℕ)
    (f : SchurBinUnits → ℕ) (n : ℕ) : ℕ :=
  (Finset.Icc (schurIndexLo vHi n) (schurIndexHi vLo n)).sup fun j => f (t[j]?.getD schurEmptyBin)

def schurCoarseScore (R S K vLo vHi : ℕ) (t : Array SchurBinUnits) : SchurScoreUnits :=
  let B := schurCeilUnits D ((vHi:ℚ)/(2*(logScale:ℚ)))
  let A := schurBinWindowSup t vLo vHi
  ⟨D,
    schurFirstErrUnits D R B,
    schurCorrectionUnits D R B (schurSumUnits D K weightUnits (A SchurBinUnits.correctionRoot)),
    schurSumUnits D K weightUnits (A SchurBinUnits.opposite),
    schurSumUnits D K weightUnits (A SchurBinUnits.sameOther),
    schurSumUnits D K weightUnits (A SchurBinUnits.coupling),
    schurFirstCouplingUnits D R S B,
    schurOverNUnits D R B,
    -((schurSumUnits D K weightUnits (A SchurBinUnits.diagonal):ℕ):ℤ)⟩

def schurCoarseWindowCheck (R S K vLo vHi : ℕ) (t : Array SchurBinUnits) : Bool :=
  (decide (0 < vLo) && (List.range' 2 (K-1)).all (fun n => decide (0 < schurIndexLo vHi n))) &&
    (schurCoarseScore R S K vLo vHi t).check

def schurWindowScoreWithLower (R S K vLo vHi : ℕ) (t : Array SchurBinUnits)
    (lower : Option ℤ) : SchurScoreUnits :=
  let C := schurCoarseScore R S K vLo vHi t
  { C with lowerLegendre := lower.getD C.lowerLegendre }

def schurWindowCheckWithLower (R S K vLo vHi : ℕ) (t : Array SchurBinUnits)
    (lower : Option ℤ) : Bool :=
  (decide (0 < vLo) && (List.range' 2 (K-1)).all (fun n => decide (0 < schurIndexLo vHi n))) &&
    (schurWindowScoreWithLower R S K vLo vHi t lower).check

/-- Try the whole logarithmic window, then each of its four quarters. -/
def schurCoarseCellCheck (R S K : ℕ) (t : Array SchurBinUnits) : Bool :=
  let a := scalarLogBin K
  let b := scalarLogBin (K+1)
  schurCoarseWindowCheck R S K a (b+1) t ||
    (List.range 4).all fun p =>
      schurCoarseWindowCheck R S K (parityWindowLo a b p) (parityWindowHi a b p) t

def schurCoarseRangeCheck (R S Kmax : ℕ) : Bool :=
  let t := schurCoarseCache R
  (List.range' 2 (Kmax-1)).all fun K => schurCoarseCellCheck R S K t

end Nuttall
