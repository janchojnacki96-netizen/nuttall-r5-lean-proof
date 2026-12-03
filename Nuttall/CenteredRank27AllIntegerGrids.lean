import Nuttall.CenteredRank27Order1CompleteGrid
import Nuttall.CenteredRank27Order2CompleteGrid
import Nuttall.CenteredRank27Order3CompleteGrid
import Nuttall.CenteredRank27Order4CompleteGrid
import Nuttall.CenteredRank27Order5CompleteGrid
import Nuttall.CenteredRank27Order6CompleteGrid
import Nuttall.CenteredRank27Order7CompleteGrid
import Nuttall.CenteredRank27Order8CompleteGrid
import Nuttall.CenteredRank27Order9CompleteGrid
import Nuttall.CenteredRank27Order10CompleteGrid
import Nuttall.CenteredRank27Order11CompleteGrid
import Nuttall.CenteredRank27Order12CompleteGrid
import Nuttall.CenteredRank27Order13CompleteGrid
import Nuttall.CenteredRank27Order14CompleteGrid
import Nuttall.CenteredRank27Order15CompleteGrid
import Nuttall.CenteredRank27Order16CompleteGrid
import Nuttall.CenteredRank27Order17CompleteGrid
import Nuttall.CenteredRank27Order18CompleteGrid
import Nuttall.CenteredRank27Order19CompleteGrid
import Nuttall.CenteredRank27Order20CompleteGrid
import Nuttall.CenteredRank27Order21CompleteGrid
import Nuttall.CenteredRank27Order22CompleteGrid
import Nuttall.CenteredRank27Order23CompleteGrid
import Nuttall.CenteredRank27Order24CompleteGrid
import Nuttall.CenteredRank27Order25CompleteGrid
import Nuttall.CenteredRank27Order26CompleteGrid
import Nuttall.CenteredRank27Order27SharedBandsAssembly
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank27_all_integer_grids :
    ∀ q ∈ List.range' 1 27, CenteredPure.checkOrderGridHorner 27 q 123 11 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 27 := by omega
  interval_cases q
  · exact centeredRank27Order1CompleteGrid_checked
  · exact centeredRank27Order2CompleteGrid_checked
  · exact centeredRank27Order3CompleteGrid_checked
  · exact centeredRank27Order4CompleteGrid_checked
  · exact centeredRank27Order5CompleteGrid_checked
  · exact centeredRank27Order6CompleteGrid_checked
  · exact centeredRank27Order7CompleteGrid_checked
  · exact centeredRank27Order8CompleteGrid_checked
  · exact centeredRank27Order9CompleteGrid_checked
  · exact centeredRank27Order10CompleteGrid_checked
  · exact centeredRank27Order11CompleteGrid_checked
  · exact centeredRank27Order12CompleteGrid_checked
  · exact centeredRank27Order13CompleteGrid_checked
  · exact centeredRank27Order14CompleteGrid_checked
  · exact centeredRank27Order15CompleteGrid_checked
  · exact centeredRank27Order16CompleteGrid_checked
  · exact centeredRank27Order17CompleteGrid_checked
  · exact centeredRank27Order18CompleteGrid_checked
  · exact centeredRank27Order19CompleteGrid_checked
  · exact centeredRank27Order20CompleteGrid_checked
  · exact centeredRank27Order21CompleteGrid_checked
  · exact centeredRank27Order22CompleteGrid_checked
  · exact centeredRank27Order23CompleteGrid_checked
  · exact centeredRank27Order24CompleteGrid_checked
  · exact centeredRank27Order25CompleteGrid_checked
  · exact centeredRank27Order26CompleteGrid_checked
  · exact centeredRank27Order27SharedBands_checked

#print axioms centeredRank27_all_integer_grids

end Nuttall
