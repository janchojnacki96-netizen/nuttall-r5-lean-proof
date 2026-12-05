import Nuttall.CenteredRank28Order1CompleteGrid
import Nuttall.CenteredRank28Order2CompleteGrid
import Nuttall.CenteredRank28Order3CompleteGrid
import Nuttall.CenteredRank28Order4CompleteGrid
import Nuttall.CenteredRank28Order5CompleteGrid
import Nuttall.CenteredRank28Order6CompleteGrid
import Nuttall.CenteredRank28Order7CompleteGrid
import Nuttall.CenteredRank28Order8CompleteGrid
import Nuttall.CenteredRank28Order9CompleteGrid
import Nuttall.CenteredRank28Order10CompleteGrid
import Nuttall.CenteredRank28Order11CompleteGrid
import Nuttall.CenteredRank28Order12CompleteGrid
import Nuttall.CenteredRank28Order13CompleteGrid
import Nuttall.CenteredRank28Order14CompleteGrid
import Nuttall.CenteredRank28Order15CompleteGrid
import Nuttall.CenteredRank28Order16CompleteGrid
import Nuttall.CenteredRank28Order17CompleteGrid
import Nuttall.CenteredRank28Order18CompleteGrid
import Nuttall.CenteredRank28Order19CompleteGrid
import Nuttall.CenteredRank28Order20CompleteGrid
import Nuttall.CenteredRank28Order21CompleteGrid
import Nuttall.CenteredRank28Order22CompleteGrid
import Nuttall.CenteredRank28Order23CompleteGrid
import Nuttall.CenteredRank28Order24CompleteGrid
import Nuttall.CenteredRank28Order25CompleteGrid
import Nuttall.CenteredRank28Order26CompleteGrid
import Nuttall.CenteredRank28Order27CompleteGrid
import Nuttall.CenteredRank28Order28SharedBandsAssembly
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank28_all_integer_grids :
    ∀ q ∈ List.range' 1 28, CenteredPure.checkOrderGridHorner 28 q 124 11 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 28 := by omega
  interval_cases q
  · exact centeredRank28Order1CompleteGrid_checked
  · exact centeredRank28Order2CompleteGrid_checked
  · exact centeredRank28Order3CompleteGrid_checked
  · exact centeredRank28Order4CompleteGrid_checked
  · exact centeredRank28Order5CompleteGrid_checked
  · exact centeredRank28Order6CompleteGrid_checked
  · exact centeredRank28Order7CompleteGrid_checked
  · exact centeredRank28Order8CompleteGrid_checked
  · exact centeredRank28Order9CompleteGrid_checked
  · exact centeredRank28Order10CompleteGrid_checked
  · exact centeredRank28Order11CompleteGrid_checked
  · exact centeredRank28Order12CompleteGrid_checked
  · exact centeredRank28Order13CompleteGrid_checked
  · exact centeredRank28Order14CompleteGrid_checked
  · exact centeredRank28Order15CompleteGrid_checked
  · exact centeredRank28Order16CompleteGrid_checked
  · exact centeredRank28Order17CompleteGrid_checked
  · exact centeredRank28Order18CompleteGrid_checked
  · exact centeredRank28Order19CompleteGrid_checked
  · exact centeredRank28Order20CompleteGrid_checked
  · exact centeredRank28Order21CompleteGrid_checked
  · exact centeredRank28Order22CompleteGrid_checked
  · exact centeredRank28Order23CompleteGrid_checked
  · exact centeredRank28Order24CompleteGrid_checked
  · exact centeredRank28Order25CompleteGrid_checked
  · exact centeredRank28Order26CompleteGrid_checked
  · exact centeredRank28Order27CompleteGrid_checked
  · exact centeredRank28Order28SharedBands_checked

#print axioms centeredRank28_all_integer_grids

end Nuttall
