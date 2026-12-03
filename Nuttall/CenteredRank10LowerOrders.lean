import Nuttall.CenteredRankOrderReplay

namespace Nuttall

/- All lower-order grids in one exact Lean replay, so the existing
highest-order proof is reused rather than recomputed. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank10LowerOrders_checked :
    (List.range' 1 9).all
      (fun q => CenteredPure.checkOrderGridHorner 10 q 100 7) = true := by native_decide

#print axioms centeredRank10LowerOrders_checked

end Nuttall
