import Nuttall.DeficitICauchyEndpointSubpoleFlux

namespace Nuttall.DeficitI
open Filter MeasureTheory Metric Set
open scoped Topology
noncomputable section

/-- The ordinary excision arcs avoid the original source on their
integration pieces. An ambient two-bank bound at the node forces zero
small-arc flux, independent of the side selected for each arc. -/
theorem closingArcIntegral_regular_node_of_ambient_bank_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {l : Filter ι} {Hinside Houtside : ℂ → E} {S : Set ℂ}
    {c w : ℂ} {R α β : ι → ℝ} {L B : ℝ} (inside : ι → Bool)
    (hc : c ≠ w) (hR : Tendsto R l (𝓝 0)) (hr : ∀ᶠ i in l, 0 < R i)
    (hSpan : ∀ᶠ i in l, |β i-α i| ≤ L)
    (hOff : ∀ᶠ i in l, ∀ θ ∈ uIoc (α i) (β i), circleMap c (R i) θ ∉ S)
    (hH : ∀ᶠ z in 𝓝 c, z ∉ S → ‖Hinside z‖ ≤ B ∧ ‖Houtside z‖ ≤ B) :
    Tendsto (fun i => closingArcIntegral (if inside i then Hinside else Houtside)
      c w (R i) (α i) (β i)) l (𝓝 0) := by
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp hH
  have hNear := hR.eventually (Iio_mem_nhds hε)
  apply closingArcIntegral_tendsto_zero_at_node_of_subpole hc hR hr
    (σ:=0) (K:=max B 0) (by norm_num) (le_max_right _ _) hSpan
  filter_upwards [hNear,hr,hOff] with i hNi hri hi θ hθ
  have hMem : circleMap c (R i) θ ∈ ball c ε := by
    rw [mem_ball,dist_eq_norm]
    have hD : ‖circleMap c (R i) θ-c‖=R i := by
      simp [circleMap,norm_mul,abs_of_pos hri]
    rw [hD]
    exact hNi
  have hB := hball _ hMem (hi θ hθ)
  have hC : ‖(if inside i then Hinside else Houtside) (circleMap c (R i) θ)‖≤B := by
    cases hI : inside i
    · simpa [hI] using hB.2
    · simpa [hI] using hB.1
  simpa only [Real.rpow_zero,div_one] using hC.trans (le_max_left B 0)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.closingArcIntegral_regular_node_of_ambient_bank_bounds
