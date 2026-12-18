import Nuttall.DeficitIAiryActualD7RegularAngles
import Nuttall.DeficitIAiryActualCircleDeltaMeasure

/-! Measured actual D7 jump on the entire physical circle.
Its finite exceptional set is now derived, not a trace or
measurability premise. -/
namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensEndpointActualExit
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Matrix.Norms.Operator ComplexConjugate Topology

noncomputable section

set_option autoImplicit false

/-- The actual whole-circle multiplication field under its
literal arclength measure, with the fixed physical parameters
and radius. The same D7 budget is used on both orientations. -/
theorem actual_d7_circle_arclength_jump_of_physical_data
    {C E Xr d ρ δ Kmax Lcap M dlo dhi : ℝ}
    {p : PhaseParameterVector} {χ : ℝ→ℝ} {chart Lc F₁ F₂ : ℂ→ℂ}
    (Q : Scales) (n : ℕ) (hn : 0<n)
    (hE : 0≤E) (hX : RightAnchor C E Xr) (hp : p∈saddleParamDomain C E)
    (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
    (hd : 0<d) (hda : 128≤d*(p 0))
    (D : PhysicalEndpointInverseCertificate (exteriorPhaseRayPoint (p 0) (p 1) 1 0)
      Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q (exteriorPhaseRayPoint (p 0) (p 1) 1 0) chart F₁ F₂ D.Z D.Z₁ 1)
    (HT : PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ))
    (HS : SzegoLocalTubeData (p 0) (p 1) Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut (p 1) χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)))
    (hL : 0≤Lcap) (hρ : 0<ρ) (hρb : ρ≤p 1) (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hU : Q.U=(10/9:ℝ)*dhi) (hρ₁ : 2*ρ≤1) (hε : 0<p 6)
    (hM : 1<M) (hdhi : 0<dhi) (hC₁ : 2*dhi≤Q.C₁) (hCutρ : Q.C₁*ρ≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hCut : (curvedCut (p 1) χ ∩ {w : ℂ | ‖w-cartPoint (p 0) (p 1)‖=ρ}).Finite)
    (lower ccw : Bool) :
    let a := p 0
    let b := p 1
    let ε := p 6
    let q := (n:ℝ)
    let G := physicalSzegoValueCap δ Kmax
    let K := 2*Real.exp (szegoInfinityExponentCap G Lcap)*
      Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*Real.sqrt (Real.sqrt (3*endpointRMax C))
    let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
      (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
    let φ := fun z : ℂ => phaseWithRoot a (p 2) (p 3) (p 4) (p 5) ε z (curvedRoot a b χ z)
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
    let Δ := fun θ : ℝ => actualD7CircleDelta q ρ a b d χ chart φ lower ccw (γ θ)
    D7CircleBudget q ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ) →
    AEMeasurable Δ μ ∧
      ∀ᵐ θ ∂μ, ‖Δ θ‖≤2*(d7CircleConstant Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G)/(q*ρ^2)) := by
  intro a b ε q G K κ φ γ μ Δ B hBranch hAxis
  obtain ⟨bad,hBad,hGood⟩ :=
    actual_d7_circle_regular_angles Q n hn hE hX hp hχ hd hda D DC HT HS hL hρ hρb hρR hρS
      hU hρ₁ hε hM hdhi hC₁ hCutρ hSmall hCut lower hBranch hAxis
  exact actual_d7_circle_delta_arclength_measurable_bound (chart:=chart) (φ:=φ)
    lower ccw B hd HT HS bad hBad hGood

end

#print axioms Nuttall.DeficitI.actual_d7_circle_arclength_jump_of_physical_data

end Nuttall.DeficitI
