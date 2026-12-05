import Nuttall.CenteredRank26Order1CompleteGrid
import Nuttall.CenteredRank26Order2CompleteGrid
import Nuttall.CenteredRank26Order3CompleteGrid
import Nuttall.CenteredRank26Order4CompleteGrid
import Nuttall.CenteredRank26Order5CompleteGrid
import Nuttall.CenteredRank26Order6CompleteGrid
import Nuttall.CenteredRank26Order7CompleteGrid
import Nuttall.CenteredRank26Order8CompleteGrid
import Nuttall.CenteredRank26Order9CompleteGrid
import Nuttall.CenteredRank26Order10CompleteGrid
import Nuttall.CenteredRank26Order11CompleteGrid
import Nuttall.CenteredRank26Order12CompleteGrid
import Nuttall.CenteredRank26Order13CompleteGrid
import Nuttall.CenteredRank26Order14CompleteGrid
import Nuttall.CenteredRank26Order15CompleteGrid
import Nuttall.CenteredRank26Order16CompleteGrid
import Nuttall.CenteredRank26Order17CompleteGrid
import Nuttall.CenteredRank26Order18CompleteGrid
import Nuttall.CenteredRank26Order19CompleteGrid
import Nuttall.CenteredRank26Order20CompleteGrid
import Nuttall.CenteredRank26Order21CompleteGrid
import Nuttall.CenteredRank26Order22CompleteGrid
import Nuttall.CenteredRank26Order23CompleteGrid
import Nuttall.CenteredRank26Order24CompleteGrid
import Nuttall.CenteredRank26Order25CompleteGrid
import Nuttall.CenteredRank26Order26CompleteGrid
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank26_all_integer_grids :
    ∀ q ∈ List.range' 1 26, CenteredPure.checkOrderGridHorner 26 q 122 11 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 26 := by omega
  interval_cases q
  · exact centeredRank26Order1CompleteGrid_checked
  · exact centeredRank26Order2CompleteGrid_checked
  · exact centeredRank26Order3CompleteGrid_checked
  · exact centeredRank26Order4CompleteGrid_checked
  · exact centeredRank26Order5CompleteGrid_checked
  · exact centeredRank26Order6CompleteGrid_checked
  · exact centeredRank26Order7CompleteGrid_checked
  · exact centeredRank26Order8CompleteGrid_checked
  · exact centeredRank26Order9CompleteGrid_checked
  · exact centeredRank26Order10CompleteGrid_checked
  · exact centeredRank26Order11CompleteGrid_checked
  · exact centeredRank26Order12CompleteGrid_checked
  · exact centeredRank26Order13CompleteGrid_checked
  · exact centeredRank26Order14CompleteGrid_checked
  · exact centeredRank26Order15CompleteGrid_checked
  · exact centeredRank26Order16CompleteGrid_checked
  · exact centeredRank26Order17CompleteGrid_checked
  · exact centeredRank26Order18CompleteGrid_checked
  · exact centeredRank26Order19CompleteGrid_checked
  · exact centeredRank26Order20CompleteGrid_checked
  · exact centeredRank26Order21CompleteGrid_checked
  · exact centeredRank26Order22CompleteGrid_checked
  · exact centeredRank26Order23CompleteGrid_checked
  · exact centeredRank26Order24CompleteGrid_checked
  · exact centeredRank26Order25CompleteGrid_checked
  · exact centeredRank26Order26CompleteGrid_checked

#print axioms centeredRank26_all_integer_grids

end Nuttall
