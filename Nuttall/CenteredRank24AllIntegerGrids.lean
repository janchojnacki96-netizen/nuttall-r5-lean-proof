import Nuttall.CenteredRank24Order1CompleteGrid
import Nuttall.CenteredRank24Order2CompleteGrid
import Nuttall.CenteredRank24Order3CompleteGrid
import Nuttall.CenteredRank24Order4CompleteGrid
import Nuttall.CenteredRank24Order5CompleteGrid
import Nuttall.CenteredRank24Order6CompleteGrid
import Nuttall.CenteredRank24Order7CompleteGrid
import Nuttall.CenteredRank24Order8CompleteGrid
import Nuttall.CenteredRank24Order9CompleteGrid
import Nuttall.CenteredRank24Order10CompleteGrid
import Nuttall.CenteredRank24Order11CompleteGrid
import Nuttall.CenteredRank24Order12CompleteGrid
import Nuttall.CenteredRank24Order13CompleteGrid
import Nuttall.CenteredRank24Order14CompleteGrid
import Nuttall.CenteredRank24Order15CompleteGrid
import Nuttall.CenteredRank24Order16CompleteGrid
import Nuttall.CenteredRank24Order17CompleteGrid
import Nuttall.CenteredRank24Order18CompleteGrid
import Nuttall.CenteredRank24Order19CompleteGrid
import Nuttall.CenteredRank24Order20CompleteGrid
import Nuttall.CenteredRank24Order21CompleteGrid
import Nuttall.CenteredRank24Order22CompleteGrid
import Nuttall.CenteredRank24Order23CompleteGrid
import Nuttall.CenteredRank24Order24CompleteGrid
import Mathlib.Tactic.IntervalCases

namespace Nuttall

/-- All discrete checks for the stated rank, organized by leading
order. The analytic implication is a separate theorem. -/
theorem centeredRank24_all_integer_grids :
    ∀ q ∈ List.range' 1 24, CenteredPure.checkOrderGridHorner 24 q 120 11 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 24 := by omega
  interval_cases q
  · exact centeredRank24Order1CompleteGrid_checked
  · exact centeredRank24Order2CompleteGrid_checked
  · exact centeredRank24Order3CompleteGrid_checked
  · exact centeredRank24Order4CompleteGrid_checked
  · exact centeredRank24Order5CompleteGrid_checked
  · exact centeredRank24Order6CompleteGrid_checked
  · exact centeredRank24Order7CompleteGrid_checked
  · exact centeredRank24Order8CompleteGrid_checked
  · exact centeredRank24Order9CompleteGrid_checked
  · exact centeredRank24Order10CompleteGrid_checked
  · exact centeredRank24Order11CompleteGrid_checked
  · exact centeredRank24Order12CompleteGrid_checked
  · exact centeredRank24Order13CompleteGrid_checked
  · exact centeredRank24Order14CompleteGrid_checked
  · exact centeredRank24Order15CompleteGrid_checked
  · exact centeredRank24Order16CompleteGrid_checked
  · exact centeredRank24Order17CompleteGrid_checked
  · exact centeredRank24Order18CompleteGrid_checked
  · exact centeredRank24Order19CompleteGrid_checked
  · exact centeredRank24Order20CompleteGrid_checked
  · exact centeredRank24Order21CompleteGrid_checked
  · exact centeredRank24Order22CompleteGrid_checked
  · exact centeredRank24Order23CompleteGrid_checked
  · exact centeredRank24Order24CompleteGrid_checked

#print axioms centeredRank24_all_integer_grids

end Nuttall
