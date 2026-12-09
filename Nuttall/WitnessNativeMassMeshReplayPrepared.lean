import Nuttall.WitnessNativeMassMeshReplayFast
import Nuttall.WitnessExpIntervalPrepared

namespace Nuttall

open W5

def witnessNativeNegativeExpPrepared (p s : ℕ)
    (prep : List FixedIntInterval × ℚ) (I : FixedIntInterval) : FixedIntInterval :=
  let D : ℤ := (2:ℤ)^p
  if (p:ℤ)*D ≤ I.lo then ⟨0,1⟩ else
    let B := I.asQInterval D
    witnessFixedRound D (witnessExpIntervalPrepared D prep s (-B.hi) (-B.lo))

theorem witnessNativeNegativeExpPrepared_eq (p n s : ℕ) (I : FixedIntInterval) :
    witnessNativeNegativeExpPrepared p s (witnessExpPrepare ((2:ℤ)^p) n) I =
      witnessNativeNegativeExp p n s I := by
  simp only [witnessNativeNegativeExpPrepared, witnessNativeNegativeExp, witnessExpIntervalPrepared_eq]

/-- Share both the uniform-origin grid and the rounded Taylor coefficients
among all exact comparisons. -/
def witnessNativeMassMeshReplayPrepared (p n s N : ℕ) (d e : ℤ)
    (πI init δ : FixedIntInterval) (step : QInterval)
    (terms : ℕ → ℕ) (mass : ℕ → ℤ) : Bool :=
  let D : ℤ := (2:ℤ)^p
  let grid := witnessUniformExpGrid D init δ N
  let prep := witnessExpPrepare D n
  (List.range N).all fun j =>
    let eu := grid[j]?.getD init
    let x := witnessNativeMeshThetaX D πI eu
    let q := witnessNativeNegativeExpPrepared p s prep x
    let B := witnessNativeMassInterval p (terms j) step (eu.asQInterval D) x q
    (decide ((p:ℤ)*D ≤ x.lo ∨ x.hi ≤ D*(2:ℤ)^s) &&
      witnessNativeThetaLogCut D p (terms j) x) &&
      witnessGridIntervalCheck d (mass j) e B

theorem witnessNativeMassMeshReplayPrepared_eq (p n s N : ℕ) (d e : ℤ)
    (πI init δ : FixedIntInterval) (step : QInterval)
    (terms : ℕ → ℕ) (mass : ℕ → ℤ) :
    witnessNativeMassMeshReplayPrepared p n s N d e πI init δ step terms mass =
      witnessNativeMassMeshReplayFast p n s N d e πI init δ step terms mass := by
  simp only [witnessNativeMassMeshReplayPrepared, witnessNativeMassMeshReplayFast,
    witnessNativeNegativeExpPrepared_eq]

#print axioms witnessNativeMassMeshReplayPrepared_eq

end Nuttall
