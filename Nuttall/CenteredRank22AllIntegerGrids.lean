import Nuttall.CenteredRank22Order1CompleteGrid
import Nuttall.CenteredRank22Order2CompleteGrid
import Nuttall.CenteredRank22Order3CompleteGrid
import Nuttall.CenteredRank22Order4CompleteGrid
import Nuttall.CenteredRank22Order5CompleteGrid
import Nuttall.CenteredRank22Order6CompleteGrid
import Nuttall.CenteredRank22Order7CompleteGrid
import Nuttall.CenteredRank22Order8CompleteGrid
import Nuttall.CenteredRank22Order9CompleteGrid
import Nuttall.CenteredRank22Order10CompleteGrid
import Nuttall.CenteredRank22Order11CompleteGrid
import Nuttall.CenteredRank22Order12CompleteGrid
import Nuttall.CenteredRank22Order13CompleteGrid
import Nuttall.CenteredRank22Order14CompleteGrid
import Nuttall.CenteredRank22Order15CompleteGrid
import Nuttall.CenteredRank22Order16CompleteGrid
import Nuttall.CenteredRank22Order17CompleteGrid
import Nuttall.CenteredRank22Order18CompleteGrid
import Nuttall.CenteredRank22Order19CompleteGrid
import Nuttall.CenteredRank22Order20CompleteGrid
import Nuttall.CenteredRank22Order21CompleteGrid
import Nuttall.CenteredRank22Order22CompleteGrid
import Mathlib.Tactic.IntervalCases

namespace Nuttall

/-- All discrete checks for the stated rank, organized by leading
order. The analytic implication is a separate theorem. -/
theorem centeredRank22_all_integer_grids :
    ∀ q ∈ List.range' 1 22, CenteredPure.checkOrderGridHorner 22 q 117 10 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 22 := by omega
  interval_cases q
  · exact centeredRank22Order1CompleteGrid_checked
  · exact centeredRank22Order2CompleteGrid_checked
  · exact centeredRank22Order3CompleteGrid_checked
  · exact centeredRank22Order4CompleteGrid_checked
  · exact centeredRank22Order5CompleteGrid_checked
  · exact centeredRank22Order6CompleteGrid_checked
  · exact centeredRank22Order7CompleteGrid_checked
  · exact centeredRank22Order8CompleteGrid_checked
  · exact centeredRank22Order9CompleteGrid_checked
  · exact centeredRank22Order10CompleteGrid_checked
  · exact centeredRank22Order11CompleteGrid_checked
  · exact centeredRank22Order12CompleteGrid_checked
  · exact centeredRank22Order13CompleteGrid_checked
  · exact centeredRank22Order14CompleteGrid_checked
  · exact centeredRank22Order15CompleteGrid_checked
  · exact centeredRank22Order16CompleteGrid_checked
  · exact centeredRank22Order17CompleteGrid_checked
  · exact centeredRank22Order18CompleteGrid_checked
  · exact centeredRank22Order19CompleteGrid_checked
  · exact centeredRank22Order20CompleteGrid_checked
  · exact centeredRank22Order21CompleteGrid_checked
  · exact centeredRank22Order22CompleteGrid_checked

#print axioms centeredRank22_all_integer_grids

end Nuttall
