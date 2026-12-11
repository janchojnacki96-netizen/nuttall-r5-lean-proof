import Nuttall.DeficitICauchyActualNativeRefinementConstructors

/-! Directed normal eligibility on the original physical stopped
contour, with the true dependent native cell schedule. Every sign
is inherited from its physical parent; parent frame sources are
unchanged and unequal counts are not padded. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI

theorem d8StoppedContour_nativeRefined_directed_traceSchedule
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (Lip : Bool → Set ℂ)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    (R : ∀ bank j, CauchyPhysicalNativeCells (M bank j)) (N : Set ℂ) (hN : N.Finite) :
    let P := d8StoppedContourSource E M
    (∀ i j, i ≠ j → (P i).closedSource ∩ (P j).closedSource ⊆ N) →
    let RR := CauchyPhysicalNativeCells.stoppedContourParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let ε := d8StoppedContourOrientation circle kind
    let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)
    ∀ i : CauchyPhysicalNativeCells.Index RR,
      ∀ᵐ s ∂volume.restrict (A i).support,
      (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier := by
  intro P hParent RR A ε carrier i
  have H := CauchyPhysicalNativeCells.physicalSources_directed_eventuallyOffContour RR ε
    (d8StoppedContourOrientation_sign circle kind hCircle) hN hParent i
  change (∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∈
      (⋃ p, (P p).closedSource) \ CauchyPhysicalNativeCells.contactNodes RR N ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ ⋃ p, (P p).closedSource) at H
  have hCarrier : (⋃ p, (P p).closedSource) = carrier := d8StoppedContour_closedSources_eq E M Lip hLip
  rwa [hCarrier] at H

end Nuttall.DeficitI
