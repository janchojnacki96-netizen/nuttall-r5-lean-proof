import Nuttall.CenteredRank32Order1SlicedAssembly
import Nuttall.CenteredRank32Order2SlicedAssembly
import Nuttall.CenteredRank32Order3SlicedAssembly
import Nuttall.CenteredRank32Order4SlicedAssembly
import Nuttall.CenteredRank32Order5SlicedAssembly
import Nuttall.CenteredRank32Order6SlicedAssembly
import Nuttall.CenteredRank32Order7SlicedAssembly
import Nuttall.CenteredRank32Order8SlicedAssembly
import Nuttall.CenteredRank32Order9SlicedAssembly
import Nuttall.CenteredRank32Order10SlicedAssembly
import Nuttall.CenteredRank32Order11SlicedAssembly
import Nuttall.CenteredRank32Order12SlicedAssembly
import Nuttall.CenteredRank32Order13SlicedAssembly
import Nuttall.CenteredRank32Order14SlicedAssembly
import Nuttall.CenteredRank32Order15SlicedAssembly
import Nuttall.CenteredRank32Order16SlicedAssembly
import Nuttall.CenteredRank32Order17SlicedAssembly
import Nuttall.CenteredRank32Order18SlicedAssembly
import Nuttall.CenteredRank32Order19SlicedAssembly
import Nuttall.CenteredRank32Order20SlicedAssembly
import Nuttall.CenteredRank32Order21SlicedAssembly
import Nuttall.CenteredRank32Order22SlicedAssembly
import Nuttall.CenteredRank32Order23SlicedAssembly
import Nuttall.CenteredRank32Order24SlicedAssembly
import Nuttall.CenteredRank32Order25SlicedAssembly
import Nuttall.CenteredRank32Order26SlicedAssembly
import Nuttall.CenteredRank32Order27SlicedAssembly
import Nuttall.CenteredRank32Order28SlicedAssembly
import Nuttall.CenteredRank32Order29SlicedAssembly
import Nuttall.CenteredRank32Order30SlicedAssembly
import Nuttall.CenteredRank32Order31SlicedAssembly
import Nuttall.CenteredRank32Order32SlicedAssembly
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem centeredRank32_all_integer_grids :
    ∀ q ∈ List.range' 1 32, CenteredPure.checkOrderGridHorner 32 q 127 12 = true := by
  intro q hq
  rw [List.mem_range'_1] at hq
  have hql : 1 ≤ q := hq.1
  have hqu : q ≤ 32 := by omega
  interval_cases q
  · exact centeredRank32Order1_sliced_checked
  · exact centeredRank32Order2_sliced_checked
  · exact centeredRank32Order3_sliced_checked
  · exact centeredRank32Order4_sliced_checked
  · exact centeredRank32Order5_sliced_checked
  · exact centeredRank32Order6_sliced_checked
  · exact centeredRank32Order7_sliced_checked
  · exact centeredRank32Order8_sliced_checked
  · exact centeredRank32Order9_sliced_checked
  · exact centeredRank32Order10_sliced_checked
  · exact centeredRank32Order11_sliced_checked
  · exact centeredRank32Order12_sliced_checked
  · exact centeredRank32Order13_sliced_checked
  · exact centeredRank32Order14_sliced_checked
  · exact centeredRank32Order15_sliced_checked
  · exact centeredRank32Order16_sliced_checked
  · exact centeredRank32Order17_sliced_checked
  · exact centeredRank32Order18_sliced_checked
  · exact centeredRank32Order19_sliced_checked
  · exact centeredRank32Order20_sliced_checked
  · exact centeredRank32Order21_sliced_checked
  · exact centeredRank32Order22_sliced_checked
  · exact centeredRank32Order23_sliced_checked
  · exact centeredRank32Order24_sliced_checked
  · exact centeredRank32Order25_sliced_checked
  · exact centeredRank32Order26_sliced_checked
  · exact centeredRank32Order27_sliced_checked
  · exact centeredRank32Order28_sliced_checked
  · exact centeredRank32Order29_sliced_checked
  · exact centeredRank32Order30_sliced_checked
  · exact centeredRank32Order31_sliced_checked
  · exact centeredRank32Order32_sliced_checked

end Nuttall
