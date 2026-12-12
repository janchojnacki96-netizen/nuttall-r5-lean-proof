import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitICauchyActualStoppedFramePair
import Nuttall.DeficitIActualShortOriginalVerticalNativeContact
import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar TruncatedDeformation RightStripBoundary

noncomputable section
set_option autoImplicit false

theorem D10ActualNativeGeometry.disjoint_frame_envelopes
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hDepth : Q.V*Q.S ≤ p 1) :
    Disjoint (J.contour.E true).closedEnvelope (J.contour.E false).closedEnvelope := by
  let E := J.contour.E
  have hA : (E true).chart.tip.im = p 1 := congrArg Complex.im (J.frame true).center
  have hB : (E false).chart.tip.im = -(p 1) := congrArg Complex.im (J.frame false).center
  exact d8ActualStoppedFrames_disjoint E (J.frame true).D (J.frame false).D
    (J.frame true).C (J.frame false).C hA hB
    (J.frame true).orientation (J.frame false).orientation
    (J.frame true).linear (J.frame false).linear (J.frame true).radius (J.frame false).radius
    (J.frame true).collarStop (J.frame false).collarStop hdhi hC hρ hDepth

/-- The remaining common input for native/auxiliary contacts is literal
exterior radius of the native bank; no separate native/vertical clearance
or finiteness assumption is necessary. -/
theorem D10ActualNativeGeometry.native_auxiliary_contacts_of_radius
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hDepth : Q.V*Q.S ≤ p 1) (hCut : Q.C₁*ρ ≤ Q.S) :
    let E := J.contour.E
    let RR := d8StoppedArcParents E J.N J.R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let Iair := fun tip => d8InternalAirySectorInterfaces (J.frame tip).D Q.C₁ (E tip).ρ
    (∀ bank tip z, z ∈ d8StoppedNativeBankCarrier E J.N bank → (E tip).ρ ≤ ‖z-(E tip).chart.tip‖) →
    (∀ i, ((A i).closedSource ∩ (Iair false ∪ Iair true)).Finite) ∧
    (∀ (i : D8StoppedArcIndex E J.N J.R) tip,
      (A i).closedSource ∩ actualOriginalVerticalDiskPiece E tip ⊆ {(E tip).outRay 0}) := by
  intro E RR A Iair hBank
  have hFrames := J.disjoint_frame_envelopes hdhi hC hρ hDepth
  have hCut' (tip : Bool) : Q.C₁*(E tip).ρ ≤ Q.S := by
    rw [show (E tip).ρ = ρ from (J.frame tip).radius]
    exact hCut
  constructor
  · intro i
    exact d8ActualStoppedArc_internalSectors_finite_contacts E J.N J.R
      (fun tip => (J.frame tip).D) hFrames hdhi hC hCut' hBank i
  · rintro ⟨p₀,k⟩ tip z ⟨hz,hv⟩
    exact actual_parent_short_original_vertical_contact_is_attachment E J.N hFrames hBank tip p₀
      ⟨(RR p₀).source_subset_parent k hz,hv⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.disjoint_frame_envelopes
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.native_auxiliary_contacts_of_radius
