import Nuttall.CenteredRankOrderReplayWithCutoff
import Nuttall.CenteredRank10Order10CompleteGrid
import Nuttall.CenteredRank10LowerOrders

namespace Nuttall

theorem signs_two_mul_rank10_fastGrid : signRegularWronskians (2*10) 10 := by
  apply signs_of_centered_order_grid_with_cutoff (Kmax:=7) (by decide) (by decide)
    (by decide) (by decide +kernel)
  intro q hq
  change CenteredPure.checkOrderGridHorner 10 q 100 7 = true
  by_cases h : q=10
  · subst q
    exact centeredRank10Order10CompleteGrid_checked
  · have hm : q ∈ List.range' 1 9 := by
      rw [List.mem_range'_1] at hq ⊢
      omega
    exact List.all_eq_true.mp centeredRank10LowerOrders_checked q hm

#print axioms signs_two_mul_rank10_fastGrid

end Nuttall
