import Nuttall.ShiftRelativeTailProof
import Nuttall.FirstWronskian

namespace Nuttall

open Filter

/-- D2-SMALL: the existing eventual upper-bound theorem
already covers the whole small-rank region on t ≥ 0. -/
theorem eventually_deficitI_small_wronskian_pos :
    ∀ᶠ q : ℕ in atTop,
      ∀ p : ℕ, 1 ≤ p → 2*p ≤ q →
        ∀ t : ℝ, 0 ≤ t →
          0 < (-1 : ℝ)^(p*(p-1)/2) *
            wronskian (psi (2*q)) p t := by
  filter_upwards
    [eventually_signRegularWronskians_two_mul]
    with q hq
  intro p hp hsmall t ht
  exact
    hq p hp (by omega : p ≤ q) t ht

/-- The order-one case is valid without an eventual
restriction on q. -/
theorem deficitI_small_order_one_pos
    (q : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 < (-1 : ℝ)^(1*(1-1)/2) *
      wronskian (psi (2*q)) 1 t :=
  signed_wronskian_order_one_pos (2*q) t ht


end Nuttall
