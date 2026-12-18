import Nuttall.DeficitIIFirstModeRefinedAugmentedCarrier
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitII
open Complex Set MeasureTheory Metric Nuttall.DeficitI CurvedRoot TruncatedDeformation
noncomputable section
set_option autoImplicit false

/-- Closedness of the literal B-face carrier, keeping the
native refinement and the actual old cut and internal Airy sectors. -/
theorem firstMode_refined_augmented_carrier_closed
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
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hClip : ∀ tip, C₁*(E tip).ρ ≤ S tip)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ) :
    IsClosed (⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i) := by
  classical
  rw [← firstMode_refined_bad_eq_augmented_height_carrier E M R D Lip hLip hTip hOut hEnds hAxis]
  have hNative : IsClosed
      (⋃ i, ((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)) i).closedSource) := by
    apply isClosed_iUnion_of_finite
    intro i
    unfold CauchyAnalyticSource.closedSource
    exact isClosed_closure
  have hSrc := (physicalMomentPoint_isClosed_range hχ hEnds)
  have hL := (d8InternalAirySectorInterfaces_isCompact (D false) (hClip false)).isClosed
  have hU := (d8InternalAirySectorInterfaces_isCompact (D true) (hClip true)).isClosed.measurableSet
  exact (hNative.union hSrc).union (hL.union hU)


/-- The same carrier is Borel. -/
theorem firstMode_refined_augmented_carrier_measurable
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
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hClip : ∀ tip, C₁*(E tip).ρ ≤ S tip)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ) :
    MeasurableSet (⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i) :=
  (firstMode_refined_augmented_carrier_closed E M R D Lip hLip hTip hOut hχ hEnds hClip hAxis).measurableSet

end
end Nuttall.DeficitII
