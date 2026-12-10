import Nuttall.DeficitICauchyClosingArcs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The local endpoint flux requires less than boundedness of the row.
This is the precise version used when the inverse Airy parametrix is
estimated by the two quarter-power factors and the physical row is bounded. -/
open Filter MeasureTheory Metric Set
open scoped Topology

namespace Nuttall.DeficitI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem closingArcIntegral_tendsto_zero_at_node_of_mass
    {ι : Type*} {l : Filter ι} {H : ι → ℂ → E} {c w : ℂ}
    {R α β M : ι → ℝ} {L : ℝ} (hc : c ≠ w)
    (hR : Tendsto R l (𝓝 0)) (hr₀ : ∀ᶠ i in l, 0 ≤ R i)
    (hM : ∀ᶠ i in l, 0 ≤ M i)
    (hMass : Tendsto (fun i => R i*M i) l (𝓝 0))
    (hSpan : ∀ᶠ i in l, |β i - α i| ≤ L)
    (hH : ∀ᶠ i in l, ∀ θ ∈ uIoc (α i) (β i), ‖H i (circleMap c (R i) θ)‖ ≤ M i) :
    Tendsto (fun i => closingArcIntegral (H i) c w (R i) (α i) (β i)) l (𝓝 0) := by
  let d : ℝ := ‖c-w‖/2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hc))
  have hrSmall : ∀ᶠ i in l, R i < d := hR.eventually (gt_mem_nhds hd)
  apply squeeze_zero_norm' _ (show Tendsto (fun i => ((R i*M i)/d)*L) l (𝓝 0) by
    simpa only [zero_div,zero_mul] using (hMass.div_const d).mul_const L)
  filter_upwards [hr₀,hrSmall,hM,hSpan,hH] with i hi hsmall hmi hspan hbounded
  have hsep (θ : ℝ) (_ : θ ∈ uIoc (α i) (β i)) : d ≤ ‖circleMap c (R i) θ-w‖ := by
    have hrad : ‖circleMap c (R i) θ-c‖ = R i := by
      simpa only [Metric.mem_sphere,dist_eq_norm] using circleMap_mem_sphere c hi θ
    have h := norm_sub_le (circleMap c (R i) θ-w) (circleMap c (R i) θ-c)
    rw [sub_sub_sub_cancel_left,hrad] at h
    dsimp [d] at *
    linarith
  calc
    _ ≤ (R i/d*M i)*|β i-α i| := closingArcIntegral_norm_le hi hd hbounded hsep
    _ ≤ (R i/d*M i)*L :=
      mul_le_mul_of_nonneg_left hspan (mul_nonneg (div_nonneg hi hd.le) hmi)
    _ = _ := by ring

/-- Every strict sub-pole bound has vanishing flux. In particular the
uncancelled Airy inverse bound `σ = 1/2` suffices for a bounded row. -/
theorem closingArcIntegral_tendsto_zero_at_node_of_subpole
    {ι : Type*} {l : Filter ι} {H : ι → ℂ → E} {c w : ℂ}
    {R α β : ι → ℝ} {L K σ : ℝ} (hc : c ≠ w)
    (hR : Tendsto R l (𝓝 0)) (hr₀ : ∀ᶠ i in l, 0 < R i)
    (hσ : σ < 1) (hK : 0 ≤ K)
    (hSpan : ∀ᶠ i in l, |β i - α i| ≤ L)
    (hH : ∀ᶠ i in l, ∀ θ ∈ uIoc (α i) (β i),
      ‖H i (circleMap c (R i) θ)‖ ≤ K/(R i)^σ) :
    Tendsto (fun i => closingArcIntegral (H i) c w (R i) (α i) (β i)) l (𝓝 0) := by
  let M (i : ι) := K/(R i)^σ
  have hm : ∀ᶠ i in l, 0 ≤ M i := hr₀.mono fun i hi =>
    div_nonneg hK (Real.rpow_nonneg hi.le _)
  have hp : 0 < 1-σ := sub_pos.mpr hσ
  have hP := (hR.rpow_const_nhds_zero hp).const_mul K
  have he : (fun i => K*(R i)^(1-σ)) =ᶠ[l] (fun i => R i*M i) := by
    filter_upwards [hr₀] with i hi
    change K*(R i)^(1-σ) = R i*(K/(R i)^σ)
    rw [Real.rpow_sub hi,Real.rpow_one]
    ring
  have hMass : Tendsto (fun i => R i*M i) l (𝓝 0) := by
    exact (by simpa only [mul_zero] using hP : Tendsto (fun i => K*(R i)^(1-σ)) l (𝓝 0)).congr' he
  exact closingArcIntegral_tendsto_zero_at_node_of_mass hc hR
    (hr₀.mono fun _ hi => hi.le) hm hMass hSpan hH

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.closingArcIntegral_tendsto_zero_at_node_of_mass
#print axioms Nuttall.DeficitI.closingArcIntegral_tendsto_zero_at_node_of_subpole
