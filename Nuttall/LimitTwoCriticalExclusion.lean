import Nuttall.LimitTwoCriticalWindow
import Nuttall.LimitTwoRolle

/-! Interface from strict sign changes in §12 to the weak RR exclusion. -/
namespace Nuttall.LimitTwo

open Filter Set

theorem eventually_not_reverseSignRegular_of_critical_alternation :
    ∀ᶠ q : ℕ in atTop,
      (∃ x : Fin (criticalWindowRadius q + 2) → ℝ, StrictMono x ∧
        (∀ i, 0 < x i) ∧ ∀ i : Fin (criticalWindowRadius q + 1),
          criticalFamily (2*q) q (criticalWindowRadius q) (x i.castSucc) *
          criticalFamily (2*q) q (criticalWindowRadius q) (x i.succ) < 0) →
      ¬ reverseSignRegular (psi (2*q)) (q + criticalWindowRadius q + 2) := by
  filter_upwards [eventually_criticalWindow_not_ordered_zeros] with q hcount halt hRR
  obtain ⟨x, hx, hx0, hs⟩ := halt
  have hc : ContinuousOn (criticalFamily (2*q) q (criticalWindowRadius q)) (Ioi 0) := by
    intro t ht
    exact (analyticAt_criticalFamily hRR (by omega) (by omega) _ ht).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hu0, hz⟩ := orderedZeros_of_alternating_signs
    (ordConnected_Ioi (a := (0:ℝ))) hc x hx hx0 hs
  exact hcount hRR u hu hu0 hz

#print axioms eventually_not_reverseSignRegular_of_critical_alternation

end Nuttall.LimitTwo
