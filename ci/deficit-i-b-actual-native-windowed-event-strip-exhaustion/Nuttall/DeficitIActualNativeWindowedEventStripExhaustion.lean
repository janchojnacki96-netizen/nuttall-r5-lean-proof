import Nuttall.DeficitIActualNativeHeightEventStripExhaustion

namespace Nuttall.DeficitI
open Complex Set MeasureTheory Filter
open scoped BigOperators Topology Matrix
noncomputable section

/-- At a fixed physical square height T, delete the common event
strips from the literal native weighted density. The fixed-window
indicator is written only in the proof; no jump or source is
changed on the retained portions. -/
theorem actual_native_windowed_event_strips_exhaust_literal_Cauchy_integrals
    {ι : Type*} [Fintype ι]
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (z : ℂ) (k : Fin 2)
    {Levels : Set ℝ} (hLevels : Levels.Finite) (T : ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let window := fun j => {s : ℝ | |y j s| ≤ T}
    let kept := fun j δ => (A j).support ∩ {s : ℝ | ∀ u ∈ Levels, δ ≤ |y j s-u|}
    (∀ j, ((A j).support ∩ y j ⁻¹' Levels).Finite) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    Tendsto (fun δ : ℝ => ∑ j, ∫ s in (kept j δ ∩ window j), G j s) (𝓝[>] (0:ℝ))
      (𝓝 (∑ j, ∫ s in ((A j).support ∩ window j), G j s)) := by
  intro A y G window kept hHits hG
  classical
  let DeltaT := fun j (s : ℝ) => if s ∈ window j then Δ j s else 0
  let GT := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (DeltaT j s)).ofLp k
  have hM (j : D8StoppedArcIndex E M R) : MeasurableSet (window j) := by
    have hY : Measurable (y j) := Complex.continuous_im.measurable.comp (A j).point_measurable
    exact measurableSet_le hY.abs measurable_const
  have he (j : D8StoppedArcIndex E M R) : GT j = (window j).indicator (G j) := by
    funext s
    by_cases hm : s ∈ window j
    · simp only [GT, G, DeltaT, if_pos hm, indicator_of_mem hm]
    · simp only [GT, DeltaT, if_neg hm, indicator_of_notMem hm, d8RowMul,
        Matrix.vecMul_zero, WithLp.ofLp_toLp, Pi.zero_apply, mul_zero]
  have hInt (j : D8StoppedArcIndex E M R) : IntegrableOn (GT j) (A j).support volume := by
    rw [he]
    exact (hG j).indicator (hM j)
  have hLim := actual_native_event_strips_exhaust_literal_Cauchy_integrals
    E M R circle kind Hminus DeltaT z k hLevels hHits hInt
  have hEq (j : D8StoppedArcIndex E M R) (B : Set ℝ) :
      (∫ s in B, GT j s) = ∫ s in B ∩ window j, G j s := by
    rw [he,integral_indicator (hM j),Measure.restrict_restrict (hM j),inter_comm]
  have hDom : Tendsto (fun δ : ℝ => ∑ j, ∫ s in kept j δ, GT j s) (𝓝[>] (0:ℝ))
      (𝓝 (∑ j, ∫ s in (A j).support, GT j s)) := hLim.2.2.2
  simpa only [hEq] using hDom

end
end Nuttall.DeficitI
