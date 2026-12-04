import Nuttall.CenteredRank30Order1CompleteGrid
import Nuttall.CenteredRank30Order2SlicedAssembly
import Nuttall.CenteredRank30Order3SlicedAssembly
import Nuttall.CenteredRank30Order4SlicedAssembly
import Nuttall.CenteredRank30Order5SlicedAssembly
import Nuttall.CenteredRank30Order6SlicedAssembly
import Nuttall.CenteredRank30Order7SlicedAssembly
import Nuttall.CenteredRank30Order8SlicedAssembly
import Nuttall.CenteredRank30Order9SlicedAssembly
import Nuttall.CenteredRank30Order10SlicedAssembly
import Nuttall.CenteredRank30Order11SlicedAssembly
import Nuttall.CenteredRank30Order12SlicedAssembly
import Nuttall.CenteredRank30Order13SlicedAssembly
import Nuttall.CenteredRank30Order14SlicedAssembly
import Nuttall.CenteredRank30Order15SlicedAssembly
import Nuttall.CenteredRank30Order16SlicedAssembly
import Nuttall.CenteredRank30Order17SlicedAssembly
import Nuttall.CenteredRank30Order18SlicedAssembly
import Nuttall.CenteredRank30Order19SlicedAssembly
import Nuttall.CenteredRank30Order20SlicedAssembly
import Nuttall.CenteredRank30Order21SlicedAssembly
import Nuttall.CenteredRank30Order22SlicedAssembly
import Nuttall.CenteredRank30Order23SlicedAssembly
import Nuttall.CenteredRank30Order24SlicedAssembly
import Nuttall.CenteredRank30Order25SlicedAssembly
import Nuttall.CenteredRank30Order26SlicedAssembly
import Nuttall.CenteredRank30Order27SlicedAssembly
import Nuttall.CenteredRank30Order28SlicedAssembly
import Nuttall.CenteredRank30Order29SlicedAssembly
import Nuttall.CenteredRank30Order30SlicedAssembly
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank30_all_integer_grids :
    ∀ q ∈ List.range' 1 30, CenteredPure.checkOrderGridHorner 30 q 125 12 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 30 := by omega
  interval_cases q
  · exact centeredRank30Order1CompleteGrid_checked
  · exact centeredRank30Order2_sliced_checked
  · exact centeredRank30Order3_sliced_checked
  · exact centeredRank30Order4_sliced_checked
  · exact centeredRank30Order5_sliced_checked
  · exact centeredRank30Order6_sliced_checked
  · exact centeredRank30Order7_sliced_checked
  · exact centeredRank30Order8_sliced_checked
  · exact centeredRank30Order9_sliced_checked
  · exact centeredRank30Order10_sliced_checked
  · exact centeredRank30Order11_sliced_checked
  · exact centeredRank30Order12_sliced_checked
  · exact centeredRank30Order13_sliced_checked
  · exact centeredRank30Order14_sliced_checked
  · exact centeredRank30Order15_sliced_checked
  · exact centeredRank30Order16_sliced_checked
  · exact centeredRank30Order17_sliced_checked
  · exact centeredRank30Order18_sliced_checked
  · exact centeredRank30Order19_sliced_checked
  · exact centeredRank30Order20_sliced_checked
  · exact centeredRank30Order21_sliced_checked
  · exact centeredRank30Order22_sliced_checked
  · exact centeredRank30Order23_sliced_checked
  · exact centeredRank30Order24_sliced_checked
  · exact centeredRank30Order25_sliced_checked
  · exact centeredRank30Order26_sliced_checked
  · exact centeredRank30Order27_sliced_checked
  · exact centeredRank30Order28_sliced_checked
  · exact centeredRank30Order29_sliced_checked
  · exact centeredRank30Order30_sliced_checked

end Nuttall
