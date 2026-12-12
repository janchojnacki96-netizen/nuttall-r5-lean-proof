import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.Finite

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

set_option maxHeartbeats 1900000 in
/-- Delete the same open height strips from every actual native D9
source, without moving any parameter, orientation or density. Finite
native preimages of the shared event heights have arclength measure
zero, even when several distinct contacts have exactly the same
height or the height has a stationary maximum/minimum. -/
theorem actual_native_event_strips_exhaust_literal_Cauchy_integrals
    {ι : Type*} [Fintype ι]
    (E : Bool→CauchyLensEndpointAssemblyData) (M : Bool→ι→CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M) (circle : Bool→ℝ)
    (kind : Bool→ι→D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R→ℝ→D8Row)
    (Δ : D8StoppedArcIndex E M R→ℝ→D8JumpMatrix) (z : ℂ) (k : Fin 2)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let kept := fun j δ => (A j).support ∩ {s : ℝ | ∀ h∈Levels, δ ≤ |y j s-h|}
    (∀ j, ((A j).support ∩ y j ⁻¹' Levels).Finite) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    (∀ j δ, MeasurableSet (kept j δ)) ∧
    (∀ j, ∀ᵐ s ∂volume.restrict (A j).support,
      ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), s∈kept j δ) ∧
    (∀ j, Tendsto (fun δ : ℝ => ∫ s in kept j δ, G j s) (𝓝[>] (0:ℝ))
      (𝓝 (∫ s in (A j).support, G j s))) ∧
    Tendsto (fun δ : ℝ => ∑ j, ∫ s in kept j δ, G j s) (𝓝[>] (0:ℝ))
      (𝓝 (∑ j, ∫ s in (A j).support, G j s)) := by
  intro A y G kept hHits hG
  classical
  have hKept (j : D8StoppedArcIndex E M R) (δ : ℝ) :
      kept j δ=(A j).support ∩ ⋂ h : Levels, {s : ℝ | δ ≤ |y j s-(h:ℝ)|} := by
    ext s
    simp only [kept,mem_inter_iff,mem_setOf_eq,mem_iInter,Subtype.forall]
  have hM (j : D8StoppedArcIndex E M R) (δ : ℝ) : MeasurableSet (kept j δ) := by
    letI : Finite Levels := hLevels.to_subtype
    rw [hKept]
    refine (A j).support_measurable.inter (MeasurableSet.iInter fun h => ?_)
    have hy : Measurable (y j) := Complex.continuous_im.measurable.comp (A j).point_measurable
    exact measurableSet_le measurable_const (hy.sub measurable_const).abs
  have hAe (j : D8StoppedArcIndex E M R) :
      ∀ᵐ s ∂volume.restrict (A j).support, ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), s∈kept j δ := by
    have hOff : ∀ᵐ s ∂(volume : Measure ℝ), s∉(A j).support ∩ y j ⁻¹' Levels := by
      rw [ae_iff]
      simp only [not_not]
      change volume ((A j).support ∩ y j ⁻¹' Levels)=0
      exact (hHits j).measure_zero volume
    filter_upwards [ae_restrict_mem (A j).support_measurable,ae_restrict_of_ae hOff] with s hs hOff'
    have hy : y j s∉Levels := fun h => hOff' ⟨hs,h⟩
    have he : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ h∈Levels, δ≤|y j s-h| := by
      apply hLevels.eventually_all.mpr
      intro h hh
      have hd : 0 < abs (y j s-h) := abs_pos.mpr (sub_ne_zero.mpr (fun e => hy (e ▸ hh)))
      have hI : Iio (abs (y j s-h)) ∈ 𝓝[>] (0:ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
      have hEvent : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), δ∈Iio (abs (y j s-h)) := hI
      filter_upwards [hEvent] with δ hδ
      exact (show δ < abs (y j s-h) from hδ).le
    exact he.mono (fun δ h => ⟨hs,h⟩)
  have hLim (j : D8StoppedArcIndex E M R) :
      Tendsto (fun δ : ℝ => ∫ s in kept j δ, G j s) (𝓝[>] (0:ℝ))
        (𝓝 (∫ s in (A j).support, G j s)) := by
    let μ := volume.restrict (A j).support
    let V := fun δ : ℝ => (kept j δ).indicator (G j)
    have hInt : Integrable (G j) μ := hG j
    have hDom : Tendsto (fun δ : ℝ => ∫ s, V δ s ∂μ) (𝓝[>] (0:ℝ))
        (𝓝 (∫ s, G j s ∂μ)) := by
      apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s => ‖G j s‖)
      · exact Eventually.of_forall (fun δ => hInt.aestronglyMeasurable.indicator (hM j δ))
      · exact Eventually.of_forall (fun δ => Eventually.of_forall (fun s => by
          by_cases hs : s∈kept j δ
          · rw [show V δ s=G j s from indicator_of_mem hs _]
          · rw [show V δ s=0 from indicator_of_notMem hs _,norm_zero]
            exact norm_nonneg _))
      · exact hInt.norm
      · filter_upwards [hAe j] with s hs
        apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => G j s) _ _).congr'
        exact hs.mono (fun δ h => (indicator_of_mem h _).symm)
    have he (δ : ℝ) : (∫ s, V δ s ∂μ) = ∫ s in kept j δ, G j s := by
      unfold V
      rw [integral_indicator (hM j δ)]
      have hsub : kept j δ ⊆ (A j).support := inter_subset_left
      change (∫ s, G j s ∂((volume.restrict (A j).support).restrict (kept j δ))) = _
      rw [Measure.restrict_restrict (hM j δ),inter_eq_left.mpr hsub]
    simpa only [he] using hDom
  exact ⟨hM,hAe,hLim,tendsto_finsetSum _ (fun j _ => hLim j)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_event_strips_exhaust_literal_Cauchy_integrals
