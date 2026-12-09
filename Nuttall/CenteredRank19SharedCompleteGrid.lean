import Nuttall.CenteredRankSharedEnvelope

namespace Nuttall

/- A single native replay keeps the verified shared-envelope kernel
loaded for all the leading orders of rank 19. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank19_all_shared_grids_checked :
    (List.range' 1 19).all
      (fun q => CenteredPure.checkOrderGridSharedEnvelope 19 q 114 9) = true := by
  native_decide

theorem centeredRank19_all_shared_grids :
    ∀ q ∈ List.range' 1 19, CenteredPure.checkOrderGridHorner 19 q 114 9 = true := by
  intro q hq
  rw [← CenteredPure.checkOrderGridSharedEnvelope_eq]
  exact List.all_eq_true.mp centeredRank19_all_shared_grids_checked q hq

#print axioms centeredRank19_all_shared_grids

end Nuttall
