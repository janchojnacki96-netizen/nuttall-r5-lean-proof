import Nuttall.WitnessNativeMassMeshReplayPrepared

namespace Nuttall

open W5

/-- Check only a consecutive range of samples, without changing either
the prepared rounding coefficients or the grid used by the full check. -/
def witnessNativeMassMeshReplaySlice (p n s N : ℕ) (d e : ℤ)
    (πI init δ : FixedIntInterval) (step : QInterval)
    (terms : ℕ → ℕ) (mass : ℕ → ℤ) (start count : ℕ) : Bool :=
  let D : ℤ := (2:ℤ)^p
  let grid := witnessUniformExpGrid D init δ N
  let prep := witnessExpPrepare D n
  (List.range' start count).all fun j =>
    let eu := grid[j]?.getD init
    let x := witnessNativeMeshThetaX D πI eu
    let q := witnessNativeNegativeExpPrepared p s prep x
    let B := witnessNativeMassInterval p (terms j) step (eu.asQInterval D) x q
    (decide ((p:ℤ)*D ≤ x.lo ∨ x.hi ≤ D*(2:ℤ)^s) &&
      witnessNativeThetaLogCut D p (terms j) x) &&
      witnessGridIntervalCheck d (mass j) e B

theorem witnessNativeMassMeshReplayPrepared_eq_slice (p n s N : ℕ) (d e : ℤ)
    (πI init δ : FixedIntInterval) (step : QInterval) (terms : ℕ → ℕ) (mass : ℕ → ℤ) :
    witnessNativeMassMeshReplayPrepared p n s N d e πI init δ step terms mass =
      witnessNativeMassMeshReplaySlice p n s N d e πI init δ step terms mass 0 N := by
  simp only [witnessNativeMassMeshReplayPrepared, witnessNativeMassMeshReplaySlice,
    List.range_eq_range']

theorem witnessNativeMassMeshReplaySlice_append (p n s N : ℕ) (d e : ℤ)
    (πI init δ : FixedIntInterval) (step : QInterval) (terms : ℕ → ℕ) (mass : ℕ → ℤ)
    (start a b : ℕ) :
    witnessNativeMassMeshReplaySlice p n s N d e πI init δ step terms mass start (a+b) =
      (witnessNativeMassMeshReplaySlice p n s N d e πI init δ step terms mass start a &&
        witnessNativeMassMeshReplaySlice p n s N d e πI init δ step terms mass (start+a) b) := by
  simp only [witnessNativeMassMeshReplaySlice, ← List.range'_append_1,List.all_append]

#print axioms witnessNativeMassMeshReplayPrepared_eq_slice
#print axioms witnessNativeMassMeshReplaySlice_append

end Nuttall
