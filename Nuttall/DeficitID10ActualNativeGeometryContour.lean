import Nuttall.DeficitID10ActualNativeGeometry
import Nuttall.DeficitID10ActualStoppedPointNonzero

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensEndpointActualLift RightStripBoundary
noncomputable section

set_option autoImplicit false

/-- The terminal geometry object is definitionally the same carrier
and charts as the native matrix. In particular H will use this
literal F and no reselected contour. -/
def D10ActualNativeGeometry.contour
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle) :
    D10ActualStoppedContour :=
  let E := fun t => (J.frame t).E
  ⟨E,J.N,J.R,J.Lip,J.lip_eq,(fun t => (J.frame t).orientation),Q,
    (fun t => d10FrameMap p t (E t).chart.tip),
    (⋃ t, d8StoppedCircleRayCarrier E t) ∪ (⋃ bank, J.Lip bank),rfl⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.contour
