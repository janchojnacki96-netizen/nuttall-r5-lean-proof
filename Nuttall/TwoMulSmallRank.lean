import Nuttall.SmallIntegrationOrders
import Nuttall.TailWronskianPersistence

namespace Nuttall

/-- The verified low-order signs also hold at exactly 2r integrations,
including at the endpoint t = 0 of Theorem 4.1. -/
theorem signRegularWronskians_two_mul_of_rank_le_eight {r : ℕ}
    (hr : 1 ≤ r) (hr₈ : r ≤ 8) : signRegularWronskians (2*r) r := by
  by_cases hr₄ : r ≤ 4
  · have h : signRegularWronskians 0 r :=
      fun p hp hpr t ht => signRegularWronskians_zero_four p hp (hpr.trans hr₄) t ht
    exact h.mono_level (Nat.zero_le _)
  by_cases hr₇ : r ≤ 7
  · have h : signRegularWronskians 1 r :=
      fun p hp hpr t ht => signRegularWronskians_one_seven p hp (hpr.trans hr₇) t ht
    exact h.mono_level (by omega)
  have h : signRegularWronskians 2 r :=
    fun p hp hpr t ht => signRegularWronskians_two_eight p hp (hpr.trans hr₈) t ht
  exact h.mono_level (by omega)

/-- The bound on the least integration level for the first eight ranks. -/
theorem kernelIntegrationOrder_le_two_mul_of_rank_le_eight {r : ℕ}
    (hr : 1 ≤ r) (hr₈ : r ≤ 8) : kernelIntegrationOrder r ≤ ((2*r : ℕ) : ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_le_eight hr hr₈).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_rank_le_eight
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_le_eight

end Nuttall
