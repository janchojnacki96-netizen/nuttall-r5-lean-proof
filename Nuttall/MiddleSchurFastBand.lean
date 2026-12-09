import Nuttall.MiddleSchurFineGroupFast

namespace Nuttall

/-- Independently replay one active-knot band of the fast group checker. -/
def MiddleSchurFineGroupData.fastBand (d : MiddleSchurFineGroupData) (K : ℕ) : Bool :=
  let t := schurCoarseCache d.firstRank
  schurCoarseCellCheck d.firstRank d.lastRank K t ||
    (List.range 4).all fun p =>
      (d.cell K p).groupQuarterFast d.firstRank d.lastRank K p 12 t

def MiddleSchurFineGroupData.fastHeader (d : MiddleSchurFineGroupData) : Bool :=
  decide (16 ≤ d.firstRank ∧ d.lastIndex ≤ 100) &&
    checkScalarCutoffIndex d.cutoffHundredths d.lastIndex

theorem MiddleSchurFineGroupData.checkFast_of_bands (d : MiddleSchurFineGroupData)
    (h₀ : d.fastHeader = true)
    (h : ∀ K, 2 ≤ K → K ≤ d.lastIndex → d.fastBand K = true) :
    d.checkFast = true := by
  change (d.fastHeader && (List.range' 2 (d.lastIndex-1)).all d.fastBand) = true
  rw [h₀,Bool.true_and]
  apply List.all_eq_true.mpr
  intro K hK
  rw [List.mem_range'_1] at hK
  exact h K (by omega) (by omega)

#print axioms MiddleSchurFineGroupData.checkFast_of_bands

end Nuttall
