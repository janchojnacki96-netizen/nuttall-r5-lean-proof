import Nuttall.DeficitIIFirstModeRefinedAugmentedCarrier
import Nuttall.DeficitIIFirstModeNativeRepresentationMarkedHeight

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set MeasureTheory Filter TruncatedDeformation CurvedRoot Metric
open scoped Matrix Matrix.Norms.Operator Topology BigOperators
noncomputable section

/-- The actual augmented carrier is closed for the signed geometry,
since the equivalent excluded set is a finite union of closed sets. -/
theorem firstMode_augmented_height_carrier_isClosed
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (Lip : Bool → Set ℂ) {a b C₁ : ℝ} {χ : ℝ → ℝ}
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ tip, C₁*(E tip).ρ ≤ S tip) :
    IsClosed (⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i) := by
  rw [← firstMode_refined_bad_eq_augmented_height_carrier E M R D Lip hLip hTip hOut hEnds hAxis]
  exact ((isClosed_iUnion_of_finite (fun i =>
    (d10StoppedSource E M R i).isClosed_closedSource)).union
      (physicalMomentPoint_isClosed_range hχ hEnds)).union
    ((d8InternalAirySectorInterfaces_isCompact (D false) (hCut false)).isClosed.union
      (d8InternalAirySectorInterfaces_isCompact (D true) (hCut true)).isClosed)

/-- Remove the finite height exclusions on the actual augmented
carrier, deriving closedness and native support inclusion. -/
theorem firstMode_native_representation_off_actual_augmented_carrier
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (Lip : Bool → Set ℂ) {a b C₁ : ℝ} {χ : ℝ → ℝ}
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ tip, C₁*(E tip).ρ ≤ S tip)
    (H : ℂ → D8Row)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) {δ : ℝ}
    (k : Fin 2) {z : ℂ} (hz : z ∉ ⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i) (marks : Finset ℝ)
    (hH : ContinuousAt (fun w => (H w).ofLp k) z) :
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i
    let A := d10StoppedSource E M R
    let J := fun w => ∑ i, ∫ s in (A i).support,
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind i:ℂ) *
        ((A i).tangent s/((A i).point s-w))) * (d8RowMul (Hminus i s) (Δ i s)).ofLp k
    (∀ i, MemLp (Hminus i) 2 ((volume : Measure ℝ).restrict (A i).support)) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support, ‖Δ i s‖ ≤ δ) →
    (∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) →
    (∀ w ∉ carrier, w.im ∉ marks → (H w).ofLp k = J w) → (H z).ofLp k = J z := by
  intro carrier A J hTrace hΔ hMeas hGood
  have HC : IsClosed carrier :=
    firstMode_augmented_height_carrier_isClosed E M R D Lip hLip hTip hOut hEnds hAxis hχ hCut
  have hCover (i : D8StoppedArcIndex E M R) : (A i).closedSource ⊆ carrier :=
    fun _ hi => mem_iUnion_of_mem (Sum.inl i) hi
  exact firstMode_native_representation_at_marked_height E M R H circle kind Hminus Δ k HC hz
    marks hH hCover hTrace hΔ hMeas hGood

end
end Nuttall.DeficitII
