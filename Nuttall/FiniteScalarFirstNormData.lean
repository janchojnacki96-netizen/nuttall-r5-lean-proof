import Nuttall.FiniteScalarFirstCell
import Nuttall.FiniteScalarNormReplay
import Mathlib.Data.Nat.Sqrt

namespace Nuttall.FirstScalarNormData

def D : ℕ := 2^20
def H : ℕ := 4096
def R : ℕ := 1450
def M₀ : ℕ := 2826
def ub : ℕ := 2401240
def coarse : ℕ := 1162003
def windows : List ℕ := [3, 5, 6, 9, 11, 13, 14, 16]

def centralSize (half : ℕ) : ℕ := M₀-4*half-8*half^2

def centralRoot (j half : ℕ) : ℕ :=
  Nat.sqrt (scalarNormBinProduct H j*centralSize half*D^2/H^4)

def centralCost (j half : ℕ) : ℕ :=
  let v := centralSize half
  let root := centralRoot j half
  let c := if 16*H^4 ≤ scalarNormBinProduct H j*v then 585 else 887
  if root = 0 then D
  else scalarNormNear D H j c root+2*scalarNormPower D (scalarNormScale D H j) half

def correctionNum (j : ℕ) : ℕ :=
  (H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j)

def correctionDen (j : ℕ) : ℕ := 8*H^2*j^2

def correctionRoot (j : ℕ) : ℕ :=
  Nat.sqrt ((correctionNum j*D^2) ⌈/⌉ correctionDen j)+1

def smallCost (j : ℕ) : ℕ :=
  ((windows.map (centralCost j)).foldr min D)+scalarNormCorrection D M₀ ub (correctionRoot j)

def firstScalarNormTable (j : ℕ) : ℕ :=
  max (smallCost j) (scalarNormLarge D H j R coarse)

theorem firstScalarNormTable_checked :
    ∀ n ∈ Finset.Icc 2 97, 0 < firstScalarBinLo n ∧
      ∀ j ∈ Finset.Icc (firstScalarBinLo n) (min 4095 (firstScalarBinHi n)),
        firstScalarNormTable j ≤ firstScalarNormBound n := by
  decide +kernel

end Nuttall.FirstScalarNormData
