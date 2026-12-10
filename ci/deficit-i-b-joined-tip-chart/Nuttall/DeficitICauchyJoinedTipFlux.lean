import Nuttall.DeficitICauchyEndpointSubpoleFlux

/-! The bounded joined source row and the two genuine quarter-power
inverse factors give half-power growth, not a full pole. -/
open Filter MeasureTheory Metric Set
open scoped Topology

namespace Nuttall.DeficitI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem closingArcIntegral_joinedTip_of_quarter_factors
    {ι : Type*} {l : Filter ι} {H : ι → ℂ → E} {c w : ℂ}
    {R α β : ι → ℝ} {L W A B : ℝ} (hc : c ≠ w)
    (hR : Tendsto R l (𝓝 0)) (hr : ∀ᶠ i in l, 0 < R i)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSpan : ∀ᶠ i in l, |β i - α i| ≤ L)
    (hH : ∀ᶠ i in l, ∀ θ ∈ uIoc (α i) (β i),
      ‖H i (circleMap c (R i) θ)‖ ≤
        W*(A/(R i)^(1/4:ℝ))*(B/(R i)^(1/4:ℝ))) :
    Tendsto (fun i => closingArcIntegral (H i) c w (R i) (α i) (β i)) l (𝓝 0) := by
  apply closingArcIntegral_tendsto_zero_at_node_of_subpole hc hR hr
    (σ := (1/2:ℝ)) (K := W*A*B) (by norm_num)
    (mul_nonneg (mul_nonneg hW hA) hB) hSpan
  filter_upwards [hr,hH] with i hi hb θ hθ
  refine (hb θ hθ).trans_eq ?_
  rw [show (1/2:ℝ) = (1/4:ℝ)+1/4 by norm_num,Real.rpow_add hi]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.closingArcIntegral_joinedTip_of_quarter_factors
