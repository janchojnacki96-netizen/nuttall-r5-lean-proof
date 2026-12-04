import Nuttall.CenteredRank29Order1CompleteGrid
import Nuttall.CenteredRank29Order2CompleteGrid
import Nuttall.CenteredRank29Order3SlicedAssembly
import Nuttall.CenteredRank29Order4SlicedAssembly
import Nuttall.CenteredRank29Order5SlicedAssembly
import Nuttall.CenteredRank29Order6SlicedAssembly
import Nuttall.CenteredRank29Order7SlicedAssembly
import Nuttall.CenteredRank29Order8SlicedAssembly
import Nuttall.CenteredRank29Order9SlicedAssembly
import Nuttall.CenteredRank29Order10SlicedAssembly
import Nuttall.CenteredRank29Order11SlicedAssembly
import Nuttall.CenteredRank29Order12SlicedAssembly
import Nuttall.CenteredRank29Order13SlicedAssembly
import Nuttall.CenteredRank29Order14SlicedAssembly
import Nuttall.CenteredRank29Order15SlicedAssembly
import Nuttall.CenteredRank29Order16SlicedAssembly
import Nuttall.CenteredRank29Order17SlicedAssembly
import Nuttall.CenteredRank29Order18SlicedAssembly
import Nuttall.CenteredRank29Order19SlicedAssembly
import Nuttall.CenteredRank29Order20SlicedAssembly
import Nuttall.CenteredRank29Order21SlicedAssembly
import Nuttall.CenteredRank29Order22SlicedAssembly
import Nuttall.CenteredRank29Order23SlicedAssembly
import Nuttall.CenteredRank29Order24SlicedAssembly
import Nuttall.CenteredRank29Order25SlicedAssembly
import Nuttall.CenteredRank29Order26SlicedAssembly
import Nuttall.CenteredRank29Order27SlicedAssembly
import Nuttall.CenteredRank29Order28SlicedAssembly
import Nuttall.CenteredRank29Order29SlicedAssembly
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank29_all_integer_grids :
    ∀ q ∈ List.range' 1 29, CenteredPure.checkOrderGridHorner 29 q 124 11 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 29 := by omega
  interval_cases q
  · exact centeredRank29Order1CompleteGrid_checked
  · exact centeredRank29Order2CompleteGrid_checked
  · exact centeredRank29Order3_sliced_checked
  · exact centeredRank29Order4_sliced_checked
  · exact centeredRank29Order5_sliced_checked
  · exact centeredRank29Order6_sliced_checked
  · exact centeredRank29Order7_sliced_checked
  · exact centeredRank29Order8_sliced_checked
  · exact centeredRank29Order9_sliced_checked
  · exact centeredRank29Order10_sliced_checked
  · exact centeredRank29Order11_sliced_checked
  · exact centeredRank29Order12_sliced_checked
  · exact centeredRank29Order13_sliced_checked
  · exact centeredRank29Order14_sliced_checked
  · exact centeredRank29Order15_sliced_checked
  · exact centeredRank29Order16_sliced_checked
  · exact centeredRank29Order17_sliced_checked
  · exact centeredRank29Order18_sliced_checked
  · exact centeredRank29Order19_sliced_checked
  · exact centeredRank29Order20_sliced_checked
  · exact centeredRank29Order21_sliced_checked
  · exact centeredRank29Order22_sliced_checked
  · exact centeredRank29Order23_sliced_checked
  · exact centeredRank29Order24_sliced_checked
  · exact centeredRank29Order25_sliced_checked
  · exact centeredRank29Order26_sliced_checked
  · exact centeredRank29Order27_sliced_checked
  · exact centeredRank29Order28_sliced_checked
  · exact centeredRank29Order29_sliced_checked

end Nuttall
