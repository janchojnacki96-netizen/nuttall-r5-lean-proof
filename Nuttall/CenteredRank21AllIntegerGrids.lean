import Nuttall.CenteredRank21Order1CompleteGrid
import Nuttall.CenteredRank21Order2CompleteGrid
import Nuttall.CenteredRank21Order3CompleteGrid
import Nuttall.CenteredRank21Order4CompleteGrid
import Nuttall.CenteredRank21Order5CompleteGrid
import Nuttall.CenteredRank21Order6CompleteGrid
import Nuttall.CenteredRank21Order7CompleteGrid
import Nuttall.CenteredRank21Order8CompleteGrid
import Nuttall.CenteredRank21Order9CompleteGrid
import Nuttall.CenteredRank21Order10CompleteGrid
import Nuttall.CenteredRank21Order11CompleteGrid
import Nuttall.CenteredRank21Order12CompleteGrid
import Nuttall.CenteredRank21Order13CompleteGrid
import Nuttall.CenteredRank21Order14CompleteGrid
import Nuttall.CenteredRank21Order15CompleteGrid
import Nuttall.CenteredRank21Order16CompleteGrid
import Nuttall.CenteredRank21Order17CompleteGrid
import Nuttall.CenteredRank21Order18CompleteGrid
import Nuttall.CenteredRank21Order19CompleteGrid
import Nuttall.CenteredRank21Order20CompleteGrid
import Nuttall.CenteredRank21Order21CompleteGrid
import Mathlib.Tactic.IntervalCases

namespace Nuttall

/-- All discrete checks for the stated rank, organized by leading
order. The analytic implication is a separate theorem. -/
theorem centeredRank21_all_integer_grids :
    ∀ q ∈ List.range' 1 21, CenteredPure.checkOrderGridHorner 21 q 116 10 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 21 := by omega
  interval_cases q
  · exact centeredRank21Order1CompleteGrid_checked
  · exact centeredRank21Order2CompleteGrid_checked
  · exact centeredRank21Order3CompleteGrid_checked
  · exact centeredRank21Order4CompleteGrid_checked
  · exact centeredRank21Order5CompleteGrid_checked
  · exact centeredRank21Order6CompleteGrid_checked
  · exact centeredRank21Order7CompleteGrid_checked
  · exact centeredRank21Order8CompleteGrid_checked
  · exact centeredRank21Order9CompleteGrid_checked
  · exact centeredRank21Order10CompleteGrid_checked
  · exact centeredRank21Order11CompleteGrid_checked
  · exact centeredRank21Order12CompleteGrid_checked
  · exact centeredRank21Order13CompleteGrid_checked
  · exact centeredRank21Order14CompleteGrid_checked
  · exact centeredRank21Order15CompleteGrid_checked
  · exact centeredRank21Order16CompleteGrid_checked
  · exact centeredRank21Order17CompleteGrid_checked
  · exact centeredRank21Order18CompleteGrid_checked
  · exact centeredRank21Order19CompleteGrid_checked
  · exact centeredRank21Order20CompleteGrid_checked
  · exact centeredRank21Order21CompleteGrid_checked

#print axioms centeredRank21_all_integer_grids

end Nuttall
