import Nuttall.DeficitINativeCircleAngleMeasurability
import Nuttall.DeficitIAiryActualWholeCircleJump
import Nuttall.DeficitICauchyLensEndpointOffContour
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! The literal physical whole-circle jump is a.e. strongly
measurable on each exact native operator source. No fresh chart,
jump matrix, angular cut or initial sample is selected. -/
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


set_option maxHeartbeats 1200000 in
theorem actual_d7_native_circle_delta_aestronglyMeasurable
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
    (lower ccw : Bool) (F : CauchyLensEndpointAssemblyData)
    (hTip : F.chart.tip=d8CircleCenter (p 0) (p 1) (!lower))
    (hAxisF : F.o=d8CircleRadial (!lower)) (hRad : F.ρ=ρ) :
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
    let Δ := actualD7CircleDelta q ρ a b d χ chart φ lower ccw
    D7CircleBudget q ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ) →
    ∀ i : Fin 24, AEStronglyMeasurable
      (fun s : ℝ => Δ ((F.analyticSource (.inl i)).point s))
      (volume.restrict (F.analyticSource (.inl i)).support) := by
  intro a b ε q G K κ φ Δ B hBranch hAxis i
  obtain ⟨hm,_⟩ := actual_d7_circle_arclength_jump_of_physical_data
    Q n hn hE hX hp hχ hd hda D DC HT HS hL hρ hρb hρR hρS hU hρ₁ hε hM hdhi hC₁ hCutρ
    hSmall hCut lower ccw B hBranch hAxis
  have hNative := F.cell_aemeasurable_of_D8_angular i Δ a b ρ (!lower) hTip hAxisF hRad (by
    cases lower <;> exact hm)
  rw [F.analyticSource_support]
  letI : TopologicalSpace.PseudoMetrizableSpace Mat := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology Mat := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  apply AEMeasurable.aestronglyMeasurable
  refine hNative.congr ?_
  have hS : MeasurableSet (F.support (.inl i)) := measurableSet_Icc
  filter_upwards [ae_restrict_mem (μ:=volume) hS] with s hs
  rw [F.analyticSource_point (.inl i) hs]

end

#print axioms Nuttall.DeficitI.actual_d7_native_circle_delta_aestronglyMeasurable

end Nuttall.DeficitI
