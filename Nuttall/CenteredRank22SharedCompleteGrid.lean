import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

/- A single native replay keeps the verified shared-envelope kernel
loaded for all the leading orders of rank 22. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank22_all_shared_grids_checked :
    (List.range' 1 22).all
      (fun q => CenteredPure.checkOrderGridSharedEnvelope 22 q 117 10) = true := by
  native_decide

theorem centeredRank22_all_shared_grids :
    ∀ q ∈ List.range' 1 22, CenteredPure.checkOrderGridHorner 22 q 117 10 = true := by
  intro q hq
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact List.all_eq_true.mp centeredRank22_all_shared_grids_checked q hq

#print axioms centeredRank22_all_shared_grids

end Nuttall
