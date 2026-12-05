import Nuttall.CenteredRank31Order1SlicedAssembly
import Nuttall.CenteredRank31Order2SlicedAssembly
import Nuttall.CenteredRank31Order3SlicedAssembly
import Nuttall.CenteredRank31Order4SlicedAssembly
import Nuttall.CenteredRank31Order5SlicedAssembly
import Nuttall.CenteredRank31Order6SlicedAssembly
import Nuttall.CenteredRank31Order7SlicedAssembly
import Nuttall.CenteredRank31Order8SlicedAssembly
import Nuttall.CenteredRank31Order9SlicedAssembly
import Nuttall.CenteredRank31Order10SlicedAssembly
import Nuttall.CenteredRank31Order11SlicedAssembly
import Nuttall.CenteredRank31Order12SlicedAssembly
import Nuttall.CenteredRank31Order13SlicedAssembly
import Nuttall.CenteredRank31Order14SlicedAssembly
import Nuttall.CenteredRank31Order15SlicedAssembly
import Nuttall.CenteredRank31Order16SlicedAssembly
import Nuttall.CenteredRank31Order17SlicedAssembly
import Nuttall.CenteredRank31Order18SlicedAssembly
import Nuttall.CenteredRank31Order19SlicedAssembly
import Nuttall.CenteredRank31Order20SlicedAssembly
import Nuttall.CenteredRank31Order21SlicedAssembly
import Nuttall.CenteredRank31Order22SlicedAssembly
import Nuttall.CenteredRank31Order23SlicedAssembly
import Nuttall.CenteredRank31Order24SlicedAssembly
import Nuttall.CenteredRank31Order25SlicedAssembly
import Nuttall.CenteredRank31Order26SlicedAssembly
import Nuttall.CenteredRank31Order27SlicedAssembly
import Nuttall.CenteredRank31Order28SlicedAssembly
import Nuttall.CenteredRank31Order29SlicedAssembly
import Nuttall.CenteredRank31Order30SlicedAssembly
import Nuttall.CenteredRank31Order31SlicedAssembly
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank31_all_integer_grids :
    ∀ q ∈ List.range' 1 31, CenteredPure.checkOrderGridHorner 31 q 126 12 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 31 := by omega
  interval_cases q
  · exact centeredRank31Order1_sliced_checked
  · exact centeredRank31Order2_sliced_checked
  · exact centeredRank31Order3_sliced_checked
  · exact centeredRank31Order4_sliced_checked
  · exact centeredRank31Order5_sliced_checked
  · exact centeredRank31Order6_sliced_checked
  · exact centeredRank31Order7_sliced_checked
  · exact centeredRank31Order8_sliced_checked
  · exact centeredRank31Order9_sliced_checked
  · exact centeredRank31Order10_sliced_checked
  · exact centeredRank31Order11_sliced_checked
  · exact centeredRank31Order12_sliced_checked
  · exact centeredRank31Order13_sliced_checked
  · exact centeredRank31Order14_sliced_checked
  · exact centeredRank31Order15_sliced_checked
  · exact centeredRank31Order16_sliced_checked
  · exact centeredRank31Order17_sliced_checked
  · exact centeredRank31Order18_sliced_checked
  · exact centeredRank31Order19_sliced_checked
  · exact centeredRank31Order20_sliced_checked
  · exact centeredRank31Order21_sliced_checked
  · exact centeredRank31Order22_sliced_checked
  · exact centeredRank31Order23_sliced_checked
  · exact centeredRank31Order24_sliced_checked
  · exact centeredRank31Order25_sliced_checked
  · exact centeredRank31Order26_sliced_checked
  · exact centeredRank31Order27_sliced_checked
  · exact centeredRank31Order28_sliced_checked
  · exact centeredRank31Order29_sliced_checked
  · exact centeredRank31Order30_sliced_checked
  · exact centeredRank31Order31_sliced_checked

end Nuttall
