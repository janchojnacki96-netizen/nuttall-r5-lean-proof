import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitIRightStripGlobalGraphRegular

namespace Nuttall.DeficitI

open Complex Set Metric CurvedRoot TruncatedDeformation
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds RightStripGlobalGraphRegular
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open LensEndpointActualLift LensEndpointPhysicalSupport LowerEndpointGraph
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The exact physical frame supplies its published collar exit and upper
phase, on the same field of the native contour, without choosing a new inverse. -/
theorem D10ActualNativeGeometry.collar_start_and_upper_phase_receipts
    {Q : Scales} {dlo dhi X ρ R₀ speed count ε : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle) (hε : p 6=ε) :
    let G := J.contour
    let D := fun tip => (J.frame tip).D
    let χ := supportCut p X
    (∀ tip right,
      let t := ((G.E tip).collar (endpointLensUpper tip right)).start
      t∈Icc 0 G.Q.S ∧
        ‖(D tip).Z (lensRay (endpointLensUpper tip right) t)-(G.E tip).chart.tip‖=ρ) ∧
    (∀ l∈closedBall (0:ℂ) G.Q.S ∩ slitPlane,
      phaseWithRoot (p 0) (p 2) (p 3) (p 4) (p 5) ε ((D true).Z l)
        (curvedRoot (p 0) (p 1) χ ((D true).Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) := by
  intro G D χ
  constructor
  · intro tip right
    have hB := (J.frame tip).bank right
    exact ⟨⟨hB.1.le,hB.2.2.1⟩,hB.2.2.2.2.1⟩
  · intro l hl
    rw [←hε]
    exact (J.frame true).slitPhase l hl

/-- The native band clipping endpoints are exactly the middle seams of the
literal stopped selector, not separately resampled stops. -/
theorem D10ActualNativeGeometry.stop_height_receipt
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle) :
    let G := J.contour
    let D := fun tip => (J.frame tip).D
    let stop : Bool → Bool → ℝ := fun tip right => if tip then J.stopU right else J.stopL right
    ∀ tip right,
      2*(G.Q.C₁*ρ) ≤ stop tip right ∧ stop tip right ≤ G.Q.S ∧
      ((D tip).Z (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
        d8ActualStoppedLensSeam G.E G.Q tip := by
  intro G D stop tip right
  have hUpper : Q.upper≤Q.S := by
    unfold Scales.upper
    linarith only [Q.t₁_lt_S]
  cases tip
  · refine ⟨(J.stopLower right).1,(J.stops right).1.2.le.trans hUpper,?_⟩
    have hs := congrArg Complex.im (J.seams right).1
    simpa [G,D,stop,D10ActualNativeGeometry.contour,d8ActualStoppedLensSeam,
      d10NativeFixedStart,d10NativeFixedEdge,(J.frame false).Z_eq,
      graphPoint,Complex.add_im,Complex.mul_im] using hs
  · refine ⟨(J.stopLower right).2,(J.stops right).2.2.le.trans hUpper,?_⟩
    have hs := congrArg Complex.im (J.seams right).2
    simpa [G,D,stop,D10ActualNativeGeometry.contour,d8ActualStoppedLensSeam,
      d10NativeFixedStart,d10NativeFixedEdge,(J.frame true).Z_eq,
      graphPoint,Complex.add_im,Complex.mul_im,neg_add_rev,add_comm,sub_eq_add_neg] using hs

/-- The support graph retained by the physical native contour already meets
the real-local regularity inputs of the pointwise wrapper. No global
measurability outside its support interval is used. -/
theorem actual_native_support_cut_regular_fields
    {C₀ E₀ X : ℝ} {p : PhaseParameterVector}
    (hE₀ : 0≤E₀) (hAnchor : RightAnchor C₀ E₀ X) (hp : p∈saddleParamDomain C₀ E₀) :
    let χ := supportCut p X
    let b := p 1
    PhaseData (p 0) b (p 2) (p 3) (p 4) (p 5) (p 6) ∧
    ContinuousOn χ (Icc (-b) b) ∧
    (∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y) ∧
    ContinuousOn (deriv χ) (Ioo (-b) b) ∧
    (∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (deriv (deriv χ) y) y) := by
  intro χ b
  obtain ⟨DP,ha,_,_⟩ := saddleParamDomain_inputs hE₀ hp
  have haX : p 0<X := ha.trans_lt (by linarith only [hAnchor.1,endpointRMax_pos C₀])
  have haχ (y : ℝ) (hy : y∈Ioo (-b) b) : AnalyticAt ℝ χ y :=
    closedZeroCoordinate_analyticAt DP haX (hAnchor.2 p hp) hy
  refine ⟨DP,closedZeroCoordinate_continuousOn hE₀ hAnchor hp,?_,?_,?_⟩
  · intro y hy
    exact (haχ y hy).differentiableAt.hasDerivAt
  · intro y hy
    exact (haχ y hy).deriv.continuousAt.continuousWithinAt
  · intro y hy
    exact (haχ y hy).deriv.differentiableAt.hasDerivAt

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.collar_start_and_upper_phase_receipts
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.stop_height_receipt
#print axioms Nuttall.DeficitI.actual_native_support_cut_regular_fields
