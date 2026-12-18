import Nuttall.DeficitID10ActualNativeContourPhysicalReceipts
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation LensEndpointAngles
noncomputable section
set_option autoImplicit false

/-- Axis, first entrance, collar end and tangent-ray direction
come from one literal endpoint frame. In particular the radius
in the entrance equality is not a new selected radius. -/
theorem firstMode_actual_native_endpoint_geometry
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count par circle)
    (tip : Bool) :
    (∀ t ∈ Icc 0 Q.S, (J.contour.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut (par 1) (supportCut par X)) ∧
    (∀ right, ((J.contour.E tip).collar (endpointLensUpper tip right)).stop = Q.C₁*ρ) ∧
    (∀ right,
      let s := ((J.contour.E tip).collar (endpointLensUpper tip right)).start
      0 ≤ s ∧ s ≤ Q.C₁*ρ ∧
        ‖(J.frame tip).D.Z (lensRay (endpointLensUpper tip right) s)-(J.contour.E tip).chart.tip‖ = ρ) ∧
    ((J.contour.E tip).ρ = ρ ∧ (J.contour.E tip).o = if tip then I else -I) := by
  refine ⟨?_,?_,?_,(J.frame tip).radius,(J.frame tip).orientation⟩
  · intro t ht
    change (J.frame tip).E.chart.Z (-(t:ℂ))∈_
    rw [(J.frame tip).Z_eq]
    exact (J.frame tip).axisCut t ht
  · intro right
    exact (J.frame tip).collarStop (endpointLensUpper tip right)
  · intro right
    have H := (J.frame tip).bank right
    exact ⟨H.1.le,H.2.1.le,H.2.2.2.2.1⟩

end
end Nuttall.DeficitII
