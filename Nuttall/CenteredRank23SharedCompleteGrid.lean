import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

/- A single native replay keeps the verified shared-envelope kernel
loaded for all the leading orders of rank 23. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank23_all_shared_grids_checked :
    (List.range' 1 23).all
      (fun q => CenteredPure.checkOrderGridSharedEnvelope 23 q 119 10) = true := by
  native_decide

theorem centeredRank23_all_shared_grids :
    ∀ q ∈ List.range' 1 23, CenteredPure.checkOrderGridHorner 23 q 119 10 = true := by
  intro q hq
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact List.all_eq_true.mp centeredRank23_all_shared_grids_checked q hq

#print axioms centeredRank23_all_shared_grids

end Nuttall
