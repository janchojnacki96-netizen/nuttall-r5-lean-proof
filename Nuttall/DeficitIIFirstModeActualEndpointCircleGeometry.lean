import Nuttall.DeficitIIFirstModeNativeEndpointGeometryInputs
import Nuttall.DeficitIIFirstModeNativeRayOfExplicitFrame

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation LensEndpointAngles
noncomputable section
set_option autoImplicit false

/-- All height and separation guards used by the physical circle
ordinary-bank adapter follow from the same endpoint geometry.
The signed order at t₀ is read from the actual old cut. -/
theorem firstMode_actual_endpoint_circle_height_guards
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count par circle)
    (hOpp : ρ < par 1) :
    let G := J.contour
    (G.E false).chart.tip.im ≤ ((G.E false).chart.Z (-(Q.t₀:ℂ))).im ∧
    ((G.E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (G.E true).chart.tip.im ∧
    (∀ tip : Bool, 2*ρ < ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖) := by
  intro G
  have hcU : (G.E true).chart.tip.im = par 1 := congrArg Complex.im (J.frame true).center
  have hcL : (G.E false).chart.tip.im = -(par 1) := congrArg Complex.im (J.frame false).center
  have ht₀ : Q.t₀ ∈ Icc 0 Q.S :=
    ⟨Q.t₀_pos.le,(Q.t₀_lt_t₁.trans Q.t₁_lt_S).le⟩
  have hL := (firstMode_actual_native_endpoint_geometry J false).1 Q.t₀ ht₀
  have hU := (firstMode_actual_native_endpoint_geometry J true).1 Q.t₀ ht₀
  have hDiff := Complex.im_le_norm ((G.E true).chart.tip-(G.E false).chart.tip)
  rw [Complex.sub_im,hcU,hcL] at hDiff
  have hStrict : 2*ρ < ‖(G.E true).chart.tip-(G.E false).chart.tip‖ := by
    linarith only [hDiff,hOpp]
  refine ⟨?_,?_,?_⟩
  · rw [hcL]
    exact hL.1.1
  · rw [hcU]
    exact hU.1.2
  · intro tip
    cases tip
    · change 2*ρ < ‖(G.E false).chart.tip-(G.E true).chart.tip‖
      rw [norm_sub_rev]
      exact hStrict
    · exact hStrict

end
end Nuttall.DeficitII
