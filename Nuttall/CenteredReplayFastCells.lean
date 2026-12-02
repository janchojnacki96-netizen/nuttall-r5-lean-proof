import Nuttall.CenteredSmallRankReplayFastKernel

namespace Nuttall

/-- Replay a single active-knot band. This separates independent exact
arithmetic checks, without changing any box or requesting stronger margins. -/
def centeredSmallRankReplayFastBand (r K : ℕ) : Bool :=
  let b := (smallRankFiniteSliceCutoff r).cutoffHundredths
  (SmallRankCentralGrid.gridCells 128 b K).all
    (SmallRankCentralGrid.checkTree (centeredShiftBackendTriangular r) true r b K 4 128)

theorem centeredSmallRankReplayFast_of_bands {r : ℕ}
    (h : ∀ K, 3 ≤ K → K ≤ centeredSmallRankLastIndex r →
      centeredSmallRankReplayFastBand r K = true) :
    centeredSmallRankReplayFast r = true := by
  change (List.range' 3 (centeredSmallRankLastIndex r - 2)).all
    (centeredSmallRankReplayFastBand r) = true
  apply List.all_eq_true.mpr
  intro K hK
  rw [List.mem_range'_1] at hK
  exact h K (by omega) (by omega)

#print axioms centeredSmallRankReplayFast_of_bands

end Nuttall
