import Nuttall.DeficitIIFirstModeSignedCutGeometry
import Nuttall.DeficitIIFirstModeNativeEndpointGeometryInputs
import Nuttall.DeficitIIFirstModeNativeRayOfExplicitFrame

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation LensEndpointAngles
noncomputable section
set_option autoImplicit false

/-- Identify the old cut with the actual internal axis in each small
endpoint disk and obtain its unique contact with that same circle.
The selected geometric chart and radius are exactly those of J. -/
theorem firstMode_actual_endpoint_cut_and_circle_contact
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count par circle)
    (hρ : 0 < ρ) (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁)
    (hClip : Q.C₁*ρ ≤ Q.S) (hTiny : Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀) :
    ∀ tip : Bool,
      (curvedCut (par 1) (supportCut par X) ∩ ball (J.contour.E tip).chart.tip ρ =
        d8InternalAiryUnitAxis (J.frame tip).D (-1) Q.C₁ ρ ∩ ball (J.contour.E tip).chart.tip ρ) ∧
      (∃ v : ℂ, curvedCut (par 1) (supportCut par X) ∩
        {z : ℂ | ‖z-cartPoint (par 0) (if tip then par 1 else -(par 1))‖=ρ} = {v}) := by
  let G := J.contour
  have hr (tip : Bool) : (G.E tip).ρ = ρ := (J.frame tip).radius
  have hAxis (tip : Bool) (t : ℝ) (ht : t ∈ Icc 0 Q.S) :
      (J.frame tip).D.Z (-(t:ℂ)) ∈ curvedCut (par 1) (supportCut par X) :=
    (J.frame tip).axisCut t ht
  have H := firstMode_signed_cut_geometry_of_tiny_radius G.E Q
    (F := G.F)
    (F₁ := fun tip => d10FrameDeriv par tip (G.E tip).chart.tip)
    (F₂ := fun tip => d10FrameSecond par tip (G.E tip).chart.tip)
    (fun tip => (J.frame tip).D) (fun tip => (J.frame tip).C)
    (firstMode_actual_native_tip_eq J) hr hρ (fun _ => hdhi) (fun _ => hC) hClip hTiny hAxis
  intro tip
  obtain ⟨H₁,H₂⟩ := H tip
  constructor
  · simpa only [hr,G] using H₁
  · simpa only [hr,G, firstMode_actual_native_tip_eq J tip] using H₂

end
end Nuttall.DeficitII
