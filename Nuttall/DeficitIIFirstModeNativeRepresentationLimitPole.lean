import Nuttall.DeficitIIFirstModeNativeCauchyIntegrable

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator Topology BigOperators
noncomputable section

/-- Extend a literal Cauchy identity from admissible nearby poles to
a limiting pole off the native carrier. In particular the limiting
pole need not avoid a set of calendar marks. No L¹ assumption on the
unweighted jump density or change of source orientation is needed. -/
theorem firstMode_native_representation_at_limit_pole
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    (H : ℂ → D8Row)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) {δ : ℝ}
    (k : Fin 2) {z : ℂ} {l : Filter ℂ} [l.NeBot] (hl : l ≤ 𝓝 z)
    (hH : ContinuousAt (fun w => (H w).ofLp k) z) :
    let A := d10StoppedSource E M R
    let J := fun w => ∑ i, ∫ s in (A i).support,
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind i:ℂ) *
        ((A i).tangent s/((A i).point s-w))) * (d8RowMul (Hminus i s) (Δ i s)).ofLp k
    z ∉ (⋃ i, (A i).closedSource) →
    (∀ i, MemLp (Hminus i) 2 ((volume : Measure ℝ).restrict (A i).support)) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support, ‖Δ i s‖ ≤ δ) →
    (∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) →
    (∀ᶠ w in l, (H w).ofLp k = J w) → (H z).ofLp k = J z := by
  intro A J hz hTrace hΔ hMeas hEq
  obtain ⟨g,_,hg,_⟩ := d8Exists_nativePaddedJumpDensity_of_factors
    (fun j => (A j).support) (fun j => (A j).support_measurable) Hminus Δ hTrace hΔ hMeas
  let f (i : D8StoppedArcIndex E M R) : CauchyArcL2 := (d8TraceRowCoordinate g k).ofLp i
  let σ (i : D8StoppedArcIndex E M R) : ℂ := (d10StoppedOrientation circle kind i:ℂ)
  have he : (fun w => ∑ i, (A i).apply (σ i) (f i) w) = J := by
    funext w
    apply Finset.sum_congr rfl
    intro i _
    exact (A i).apply_eq_literalDensity (σ i) (f i)
      (fun s => (d8RowMul (Hminus i s) (Δ i s)).ofLp k) (hg i k) w
  have hc : ContinuousAt J z := by
    rw [← he]
    exact (cauchyFiniteContour_hasDerivAt A σ f hz).continuousAt
  have heq : (fun w => (H w).ofLp k) =ᶠ[l] J := hEq
  exact tendsto_nhds_unique (hH.tendsto.mono_left hl)
    ((hc.tendsto.mono_left hl).congr' heq.symm)

end
end Nuttall.DeficitII
