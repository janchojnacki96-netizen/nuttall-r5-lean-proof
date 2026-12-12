import Nuttall.DeficitILensPhysicalEndpointSupportDelta

/-! Retain the signed support's physical tube and off-cut admission
along with the B43 norm receipt, all at the very same first exit.
The endpoint phase, geometry, and norm theorems are reused. -/

noncomputable section

namespace Nuttall.DeficitI.ActualEndpointLensDelta

open Complex Metric Set
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointActualLift
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.LensEndpointPhysicalSupport
open Nuttall.DeficitI.LensCentralDamping
open Nuttall.DeficitI.ActualEndpointLensGeometry
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
theorem physical_endpoint_model_support_actual_receipts
    {C E X ρ dlo dhi T mx Acc depth rLift : ℝ}
    {δ Kmax d Pcap M L n : ℝ}
    {p : PhaseParameterVector} {F₁ F₂ : ℂ→ℂ}
    (q : Scales) (tipUpper right : Bool)
    (hE : 0≤E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hρ : ρ∈Ioc 0 q.ρmax) (hρb : ρ≤p 1) (hdlo : 0<dlo) (hdhi : 0<dhi) (hrLift : 0<rLift)
    (hCsmall : 2*q.c₁≤q.C₁) (hCd : 2*dhi≤q.C₁)
    (hVE : q.V=((8/9:ℝ)*dlo)⁻¹)
    (hDepth : q.V*q.S≤depth) (hDepthB : depth≤p 1)
    (hDepthG : depth≤q.my*(T/2)) (hT : q.t₁<T)
    (hDepthLift : depth≤rLift^2/(2*(1+q.V/q.my)))
    (hsmall : (q.c₁ * ρ / q.m) ≤ (mx * q.t₀ / 2)) (hM : 2*q.V*q.C₁ < M)
    (hL : 0≤L) (hn : 0≤n)
    (D : PhysicalEndpointInverseCertificate
      (supportTip p (sideSign tipUpper)) (supportChart p (sideSign tipUpper))
      q.R q.S dlo dhi q.K)
    (DC : Chart q (supportTip p (sideSign tipUpper))
      (fun w => supportChart p (sideSign tipUpper) (w-supportTip p (sideSign tipUpper)))
      F₁ F₂ D.Z D.Z₁ (sideSign tipUpper))
    (Ray : PhysicalInwardRayData
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p (sideSign tipUpper)) (sideSign tipUpper) T mx q.my q.V Acc)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p (sideSign tipUpper)) (sideSign tipUpper) T mx q.my q.V Acc)
    (hChart : ∀ y∈Icc 0 (q.my*(T/2)),
      supportChart p (sideSign tipUpper)
        (D.Z (-(G.index y:ℂ))-supportTip p (sideSign tipUpper))= -(G.index y:ℂ))
    (hLocal : ∀ v∈ball (0:ℂ) rLift,
      AnalyticAt ℂ (supportPhase p (sideSign tipUpper)) v ∧
      coverL (supportH p (sideSign tipUpper)) (supportKappa (sideSign tipUpper)) v^3=
        -(3/4:ℂ)*supportPhase p (sideSign tipUpper) v)
    (hQ : ∀ ξ∈closedBall (0:ℂ) q.R, 0<(chartQ (supportH p (sideSign tipUpper)) ξ).re) :
    let χ := supportCut p X
    PhysicalCutTubeClearance (p 0) δ Kmax d ρ M Pcap (curvedCut (p 1) χ) →
    SzegoLocalTubeData (p 0) (p 1) X L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut (p 1) χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)) →
    let upper := endpointLensUpper tipUpper right
    let c := endpointSupportDecayConstant q.V q.c₁ q.C₁
    ∃ rExit : ℝ, 0<rExit ∧ rExit<q.C₁*ρ ∧ rExit≤q.S ∧
      ‖D.Z (lensRay upper rExit)-supportTip p (sideSign tipUpper)‖=ρ ∧
      (∀ t∈Icc 0 q.S, rExit<t → ρ<‖D.Z (lensRay upper t)-supportTip p (sideSign tipUpper)‖) ∧
      ∀ l∈modelSupport ρ q.c₁ q.C₁ rExit q.upper upper,
        let w := D.Z l
        w∈physicalCutTube (curvedCut (p 1) χ) (M*ρ) ∧ w∉curvedCut (p 1) χ ∧
        ‖physicalOuterLensDelta (p 0) (p 1) d n χ (deriv χ) w (physicalSupportPhase p X w)‖ ≤
          (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*Real.exp (-(n*c*ρ^(3/2:ℝ))) := by
  intro χ HT HS upper c
  obtain ⟨hAxis,rExit,hExit₀,hExit,hExitS,hCircle,hAfter,hPhi⟩ :=
    physical_model_support_signed_decay q tipUpper right hE hX hp hρ hdlo hdhi hrLift
      hCsmall hCd hVE hDepth hDepthB hDepthG hT hDepthLift hsmall D DC Ray G hChart hLocal hQ
  have hCpos : 0<q.C₁ := by linarith only [hdhi,hCd]
  have hUpper : q.upper≤q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hLUpper : q.lower≤q.upper := by unfold Scales.lower Scales.upper; linarith only [q.t₀_pos,q.t₀_lt_t₁,q.t₁_lt_S]
  have hEnd := (q.transition_radius hρ).trans hLUpper
  have hU : (10/9:ℝ)*dhi≤q.C₁ := by linarith only [hCd,hdhi]
  have hYS : ((8/9:ℝ)*dlo)⁻¹*q.S≤p 1 := by rw [←hVE]; exact hDepth.trans hDepthB
  have hM' : 2*((8/9:ℝ)*dlo)⁻¹*q.C₁<M := by rwa [←hVE]
  have hOff (l : ℂ) (hl : l∈modelSupport ρ q.c₁ q.C₁ rExit q.upper upper) :
      D.Z l∉curvedCut (p 1) χ := (hPhi l hl).1
  have hMetric :=
    endpoint_support_point_tube_and_tip_distances (upper:=upper)
      (a:=p 0) (b:=p 1) (σ:=sideSign tipUpper) (rExit:=rExit) (rEnd:=q.upper) (χ:=χ)
      DC.sign hρ.1 hρb q.c₁_pos hCpos hCsmall hExit₀ hExit.le hEnd hUpper hdlo hdhi
      hU hYS hM' D hAxis hOff hCircle hAfter
  have hExp (l : ℂ) (hl : l∈modelSupport ρ q.c₁ q.C₁ rExit q.upper upper) :
      ‖Complex.exp (-(physicalSupportPhase p X (D.Z l)))‖ ≤ Real.exp (-(c*ρ^(3/2:ℝ))) := by
    have hreal := (hPhi l hl).2.1
    rw [Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg hreal)
  have hBound :=
    actual_endpoint_support_delta_norm_le (upper:=upper)
      (a:=p 0) (b:=p 1) (u:=p 2) (h:=p 3) (R:=p 4) (lam:=p 5) (ε:=p 6) (σ:=sideSign tipUpper)
      (rExit:=rExit) (rEnd:=q.upper) (c:=c) (χ:=χ) (χ':=deriv χ)
      DC.sign hρ.1 hρb q.c₁_pos hCpos hCsmall hExit₀ hExit.le hEnd hUpper hdlo hdhi
      hU hYS hM' hL hn D HT HS hAxis hOff hCircle hAfter hExp
  refine ⟨rExit,hExit₀,hExit,hExitS,hCircle,hAfter,?_⟩
  intro l hl w
  obtain ⟨hTube,hNot,_,_⟩ := hMetric l hl
  exact ⟨hTube,hNot,hBound l hl⟩

end Nuttall.DeficitI.ActualEndpointLensDelta

#print axioms Nuttall.DeficitI.ActualEndpointLensDelta.physical_endpoint_model_support_actual_receipts
