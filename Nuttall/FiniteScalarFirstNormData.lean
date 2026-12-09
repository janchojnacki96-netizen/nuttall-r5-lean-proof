import Nuttall.FiniteScalarFirstCell
import Nuttall.FiniteScalarNormTable

namespace Nuttall.FirstScalarNormData

def D : ℕ := 2^20
def H : ℕ := 4096
def R : ℕ := 1450
def M₀ : ℕ := 2826
def ub : ℕ := 2401240
def coarse : ℕ := 1162003
def windows : List ℕ := [3, 5, 6, 9, 11, 13, 14, 16]

def tableParameters : ScalarNormParameters := ⟨R, M₀, ub, coarse, windows⟩

def firstScalarNormTable (j : ℕ) : ℕ := tableParameters.normTable j

theorem firstScalarNormTable_checked :
    ∀ n ∈ Finset.Icc 2 97, 0 < firstScalarBinLo n ∧
      ∀ j ∈ Finset.Icc (firstScalarBinLo n) (min 4095 (firstScalarBinHi n)),
        firstScalarNormTable j ≤ firstScalarNormBound n := by
  decide +kernel

end Nuttall.FirstScalarNormData
