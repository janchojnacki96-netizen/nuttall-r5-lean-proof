import Nuttall.CenteredRank25Order1CompleteGrid
import Nuttall.CenteredRank25Order2CompleteGrid
import Nuttall.CenteredRank25Order3CompleteGrid
import Nuttall.CenteredRank25Order4CompleteGrid
import Nuttall.CenteredRank25Order5CompleteGrid
import Nuttall.CenteredRank25Order6CompleteGrid
import Nuttall.CenteredRank25Order7CompleteGrid
import Nuttall.CenteredRank25Order8CompleteGrid
import Nuttall.CenteredRank25Order9CompleteGrid
import Nuttall.CenteredRank25Order10CompleteGrid
import Nuttall.CenteredRank25Order11CompleteGrid
import Nuttall.CenteredRank25Order12CompleteGrid
import Nuttall.CenteredRank25Order13CompleteGrid
import Nuttall.CenteredRank25Order14CompleteGrid
import Nuttall.CenteredRank25Order15CompleteGrid
import Nuttall.CenteredRank25Order16CompleteGrid
import Nuttall.CenteredRank25Order17CompleteGrid
import Nuttall.CenteredRank25Order18CompleteGrid
import Nuttall.CenteredRank25Order19CompleteGrid
import Nuttall.CenteredRank25Order20CompleteGrid
import Nuttall.CenteredRank25Order21CompleteGrid
import Nuttall.CenteredRank25Order22CompleteGrid
import Nuttall.CenteredRank25Order23CompleteGrid
import Nuttall.CenteredRank25Order24CompleteGrid
import Nuttall.CenteredRank25Order25CompleteGrid
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank25_all_integer_grids :
    ∀ q ∈ List.range' 1 25, CenteredPure.checkOrderGridHorner 25 q 121 11 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 25 := by omega
  interval_cases q
  · exact centeredRank25Order1CompleteGrid_checked
  · exact centeredRank25Order2CompleteGrid_checked
  · exact centeredRank25Order3CompleteGrid_checked
  · exact centeredRank25Order4CompleteGrid_checked
  · exact centeredRank25Order5CompleteGrid_checked
  · exact centeredRank25Order6CompleteGrid_checked
  · exact centeredRank25Order7CompleteGrid_checked
  · exact centeredRank25Order8CompleteGrid_checked
  · exact centeredRank25Order9CompleteGrid_checked
  · exact centeredRank25Order10CompleteGrid_checked
  · exact centeredRank25Order11CompleteGrid_checked
  · exact centeredRank25Order12CompleteGrid_checked
  · exact centeredRank25Order13CompleteGrid_checked
  · exact centeredRank25Order14CompleteGrid_checked
  · exact centeredRank25Order15CompleteGrid_checked
  · exact centeredRank25Order16CompleteGrid_checked
  · exact centeredRank25Order17CompleteGrid_checked
  · exact centeredRank25Order18CompleteGrid_checked
  · exact centeredRank25Order19CompleteGrid_checked
  · exact centeredRank25Order20CompleteGrid_checked
  · exact centeredRank25Order21CompleteGrid_checked
  · exact centeredRank25Order22CompleteGrid_checked
  · exact centeredRank25Order23CompleteGrid_checked
  · exact centeredRank25Order24CompleteGrid_checked
  · exact centeredRank25Order25CompleteGrid_checked

#print axioms centeredRank25_all_integer_grids

end Nuttall
