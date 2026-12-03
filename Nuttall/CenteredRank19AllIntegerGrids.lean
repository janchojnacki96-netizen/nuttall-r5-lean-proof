import Nuttall.CenteredRank19Order1CompleteGrid
import Nuttall.CenteredRank19Order2CompleteGrid
import Nuttall.CenteredRank19Order3CompleteGrid
import Nuttall.CenteredRank19Order4CompleteGrid
import Nuttall.CenteredRank19Order5CompleteGrid
import Nuttall.CenteredRank19Order6CompleteGrid
import Nuttall.CenteredRank19Order7CompleteGrid
import Nuttall.CenteredRank19Order8CompleteGrid
import Nuttall.CenteredRank19Order9CompleteGrid
import Nuttall.CenteredRank19Order10CompleteGrid
import Nuttall.CenteredRank19Order11CompleteGrid
import Nuttall.CenteredRank19Order12CompleteGrid
import Nuttall.CenteredRank19Order13CompleteGrid
import Nuttall.CenteredRank19Order14CompleteGrid
import Nuttall.CenteredRank19Order15CompleteGrid
import Nuttall.CenteredRank19Order16CompleteGrid
import Nuttall.CenteredRank19Order17CompleteGrid
import Nuttall.CenteredRank19Order18CompleteGrid
import Nuttall.CenteredRank19Order19CompleteGrid
import Mathlib.Tactic.IntervalCases

namespace Nuttall

/-- All discrete checks for the stated rank, organized by leading
order. The analytic implication is a separate theorem. -/
theorem centeredRank19_all_integer_grids :
    ∀ q ∈ List.range' 1 19, CenteredPure.checkOrderGridHorner 19 q 114 9 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 19 := by omega
  interval_cases q
  · exact centeredRank19Order1CompleteGrid_checked
  · exact centeredRank19Order2CompleteGrid_checked
  · exact centeredRank19Order3CompleteGrid_checked
  · exact centeredRank19Order4CompleteGrid_checked
  · exact centeredRank19Order5CompleteGrid_checked
  · exact centeredRank19Order6CompleteGrid_checked
  · exact centeredRank19Order7CompleteGrid_checked
  · exact centeredRank19Order8CompleteGrid_checked
  · exact centeredRank19Order9CompleteGrid_checked
  · exact centeredRank19Order10CompleteGrid_checked
  · exact centeredRank19Order11CompleteGrid_checked
  · exact centeredRank19Order12CompleteGrid_checked
  · exact centeredRank19Order13CompleteGrid_checked
  · exact centeredRank19Order14CompleteGrid_checked
  · exact centeredRank19Order15CompleteGrid_checked
  · exact centeredRank19Order16CompleteGrid_checked
  · exact centeredRank19Order17CompleteGrid_checked
  · exact centeredRank19Order18CompleteGrid_checked
  · exact centeredRank19Order19CompleteGrid_checked

#print axioms centeredRank19_all_integer_grids

end Nuttall
