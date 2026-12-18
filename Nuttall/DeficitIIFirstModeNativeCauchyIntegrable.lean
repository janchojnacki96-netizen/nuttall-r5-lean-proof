import Nuttall.DeficitID10NativeBoundaryData
import Nuttall.DeficitIActualAugmentedOrderedHeightBand

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator
noncomputable section

/-- Absolute integrability of each exact signed native Cauchy term
away from the augmented carrier. The support may be an unbounded ray.
The same physical L² traces and essentially bounded jumps suffice. -/
theorem firstMode_native_cauchy_integrable_off_augmented_carrier
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ → ℝ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) {δ : ℝ}
    {z : ℂ} (hz : z ∉ ⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i)
    (k : Fin 2) :
    let A := d10StoppedSource E M R
    (∀ i, MemLp (Hminus i) 2 ((volume : Measure ℝ).restrict (A i).support)) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support, ‖Δ i s‖ ≤ δ) →
    (∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) →
    ∀ i, IntegrableOn (fun s =>
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind i:ℂ) *
        ((A i).tangent s/((A i).point s-z))) * (d8RowMul (Hminus i s) (Δ i s)).ofLp k)
      (A i).support volume := by
  intro A hH hΔ hMeas i
  obtain ⟨g,_,hg,_⟩ := d8Exists_nativePaddedJumpDensity_of_factors
    (fun j => (A j).support) (fun j => (A j).support_measurable) Hminus Δ hH hΔ hMeas
  have hoff : z ∉ (A i).closedSource := by
    intro hi
    exact hz (mem_iUnion_of_mem (Sum.inl i) hi)
  obtain ⟨e,he,hgap⟩ := (A i).gap_of_notMem_closedSource hoff
  let f : CauchyArcL2 := (d8TraceRowCoordinate g k).ofLp i
  have hI := ((A i).hasDerivAt_of_gap (d10StoppedOrientation circle kind i:ℂ) f he hgap).1
  apply hI.congr
  filter_upwards [ae_restrict_of_ae (hg i k),ae_restrict_mem (A i).support_measurable] with s hgs hs
  change _ * f s = _ * (d8RowMul (Hminus i s) (Δ i s)).ofLp k
  rw [show f s = (d8RowMul (Hminus i s) (Δ i s)).ofLp k by
    simpa only [indicator_of_mem hs] using hgs]

end
end Nuttall.DeficitII
