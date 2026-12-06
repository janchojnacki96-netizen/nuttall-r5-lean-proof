import Nuttall.CenteredRankOrderReplayWithCutoff
import Nuttall.CenteredRank9Order9CompleteGrid
import Nuttall.CenteredRank9LowerOrders

namespace Nuttall

theorem signs_two_mul_rank9_fastGrid : signRegularWronskians (2*9) 9 := by
  apply signs_of_centered_order_grid_with_cutoff (Kmax:=7) (by decide) (by decide)
    (by decide) (by decide +kernel)
  intro q hq
  change CenteredPure.checkOrderGridHorner 9 q 100 7 = true
  by_cases h : q=9
  · subst q
    exact centeredRank9Order9CompleteGrid_checked
  · have hm : q ∈ List.range' 1 8 := by
      rw [List.mem_range'_1] at hq ⊢
      omega
    exact List.all_eq_true.mp centeredRank9LowerOrders_checked q hm

#print axioms signs_two_mul_rank9_fastGrid

end Nuttall
