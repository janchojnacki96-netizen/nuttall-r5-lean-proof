import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
Sharp-enough bounds for closing arcs in a sectorwise Cauchy formula.
Interfaces use the angular interval and a sectorial bound (not a single
value at a corner or a common boundary extension across a jump).
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Nuttall.DeficitI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Unnormalised oriented Cauchy integral on an angular piece of a circle. -/
noncomputable def closingArcIntegral (H : ℂ → E) (c w : ℂ) (R α β : ℝ) : E :=
  ∫ θ in α..β, (deriv (circleMap c R) θ / (circleMap c R θ - w)) • H (circleMap c R θ)

/-- Absolute value of the angular interval handles either traversal. -/
theorem closingArcIntegral_norm_le
    {H : ℂ → E} {c w : ℂ} {R α β M D : ℝ} (hR : 0 ≤ R) (hD : 0 < D)
    (hH : ∀ θ ∈ uIoc α β, ‖H (circleMap c R θ)‖ ≤ M)
    (hsep : ∀ θ ∈ uIoc α β, D ≤ ‖circleMap c R θ - w‖) :
    ‖closingArcIntegral H c w R α β‖ ≤ (R / D * M) * |β - α| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ hθ
  have hd : 0 < ‖circleMap c R θ - w‖ := hD.trans_le (hsep θ hθ)
  rw [norm_smul, norm_div, deriv_circleMap, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero, abs_of_nonneg hR]
  exact mul_le_mul (div_le_div_of_nonneg_left hR hD (hsep θ hθ)) (hH θ hθ)
    (norm_nonneg _) (div_nonneg hR hD.le)

/-- Closing arcs around a finite node vanish even when bank values differ
or sectorial functions change as the radius shrinks. -/
theorem closingArcIntegral_tendsto_zero_at_node
    {ι : Type*} {l : Filter ι} {H : ι → ℂ → E} {c w : ℂ}
    {R α β : ι → ℝ} {M L : ℝ} (hc : c ≠ w)
    (hR : Tendsto R l (𝓝 0)) (hr₀ : ∀ᶠ i in l, 0 ≤ R i)
    (hM : 0 ≤ M)
    (hSpan : ∀ᶠ i in l, |β i - α i| ≤ L)
    (hH : ∀ᶠ i in l, ∀ θ ∈ uIoc (α i) (β i), ‖H i (circleMap c (R i) θ)‖ ≤ M) :
    Tendsto (fun i => closingArcIntegral (H i) c w (R i) (α i) (β i)) l (𝓝 0) := by
  have hdist : 0 < ‖c - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
  let d : ℝ := ‖c - w‖ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hrSmall : ∀ᶠ i in l, R i < d := hR.eventually (gt_mem_nhds hd)
  apply squeeze_zero_norm' _ (show Tendsto (fun i => (R i / d * M) * L) l (𝓝 0) by
    simpa using ((hR.div_const d).mul_const M).mul_const L)
  filter_upwards [hr₀, hrSmall, hSpan, hH] with i hi hsmall hspan hbounded
  have hsep (θ : ℝ) (_ : θ ∈ uIoc (α i) (β i)) :
      d ≤ ‖circleMap c (R i) θ - w‖ := by
    have hrad : ‖circleMap c (R i) θ - c‖ = R i := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using circleMap_mem_sphere c hi θ
    have h := norm_sub_le (circleMap c (R i) θ - w) (circleMap c (R i) θ - c)
    rw [sub_sub_sub_cancel_left, hrad] at h
    dsimp [d] at *
    linarith
  exact (closingArcIntegral_norm_le hi hd hbounded hsep).trans
    (mul_le_mul_of_nonneg_left hspan (mul_nonneg (div_nonneg hi hd.le) hM))

/-- Closing arcs at infinity only require a uniform o(1) bound on the
sectorial values on their union, even if they cross different banks. -/
theorem closingArcIntegral_tendsto_zero_outer
    {ι : Type*} {l : Filter ι} {H : ι → ℂ → E} {w : ℂ}
    {R α β M : ι → ℝ} {L : ℝ}
    (hR : Tendsto R l atTop) (hM : Tendsto M l (𝓝 0))
    (hSpan : ∀ᶠ i in l, |β i - α i| ≤ L)
    (hH : ∀ᶠ i in l, ∀ θ ∈ uIoc (α i) (β i), ‖H i (circleMap 0 (R i) θ)‖ ≤ M i) :
    Tendsto (fun i => closingArcIntegral (H i) 0 w (R i) (α i) (β i)) l (𝓝 0) := by
  have hr : ∀ᶠ i in l, max 1 (2 * ‖w‖) ≤ R i := hR.eventually_ge_atTop _
  apply squeeze_zero_norm' _ (show Tendsto (fun i => (2 : ℝ) * (M i * |β i - α i|)) l (𝓝 0) by
    have hb' : ∀ᶠ i in l, ‖M i * |β i - α i|‖ ≤ ‖M i‖ * L := by
      filter_upwards [hSpan] with i hi
      simp only [norm_mul, Real.norm_eq_abs, abs_abs]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    have hlim : Tendsto (fun i => ‖M i‖ * L) l (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hM).mul_const L
    have h0 := squeeze_zero_norm' hb' hlim 
    exact by simpa using h0.const_mul (2 : ℝ))
  filter_upwards [hr, hH] with i hi hbounded
  have hRi : 0 < R i := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hi)
  have hW : 2 * ‖w‖ ≤ R i := (le_max_right _ _).trans hi
  have hsep (θ : ℝ) (_ : θ ∈ uIoc (α i) (β i)) :
      R i / 2 ≤ ‖circleMap 0 (R i) θ - w‖ := by
    have h := norm_sub_le (circleMap 0 (R i) θ - w) (-w)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_circleMap_zero,
      abs_of_nonneg hRi.le] at h
    linarith
  calc
    ‖closingArcIntegral (H i) 0 w (R i) (α i) (β i)‖ ≤
        (R i / (R i / 2) * M i) * |β i - α i| :=
      closingArcIntegral_norm_le hRi.le (by positivity) hbounded hsep
    _ = 2 * (M i * |β i - α i|) := by
      rw [show R i / (R i / 2) = 2 by field_simp [hRi.ne']]
      ring

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.closingArcIntegral_norm_le
#print axioms Nuttall.DeficitI.closingArcIntegral_tendsto_zero_at_node
#print axioms Nuttall.DeficitI.closingArcIntegral_tendsto_zero_outer
