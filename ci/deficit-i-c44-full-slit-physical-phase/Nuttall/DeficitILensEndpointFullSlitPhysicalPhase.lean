import Nuttall.DeficitIPhysicalTipFullSlitSupport
import Nuttall.DeficitILensEndpointActualSupportPhase
import Nuttall.DeficitILensActualEndpointSupport

/-! The same physical C44 inverse and actual collar anchor fix the
principal phase throughout the *whole model slit disk*, not just
its bank-support curves. Sector jumps remain separate. -/
namespace Nuttall.DeficitI.LensEndpointActualSupportPhase

open Complex Set Metric
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointCollarAnchor
open Nuttall.DeficitI.LensEndpointActualLift
open Nuttall.DeficitI.LensActualEndpointSupport

noncomputable section

theorem actual_phase_on_full_model_slit
    {C E X ρ dlo dhi T mx Acc depth rLift : ℝ}
    {p : PhaseParameterVector} {F₁ F₂ : ℂ→ℂ}
    (q : Scales) (tipUpper right : Bool)
    (hE : 0≤E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hρ : ρ∈Ioc 0 q.ρmax) (hdlo : 0<dlo) (hrLift : 0<rLift)
    (hVE : q.V=((8/9:ℝ)*dlo)⁻¹)
    (hDepth : q.V*q.S≤depth) (hDepthB : depth≤p 1)
    (hDepthG : depth≤q.my*(T/2)) (hT : q.t₁<T)
    (hDepthLift : depth≤rLift^2/(2*(1+q.V/q.my)))
    (hsmall : q.c₁*ρ/q.m≤mx*q.t₀/2)
    (hCsmall : 2*q.c₁≤q.C₁)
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
    ∀ l ∈ closedBall (0:ℂ) q.S ∩ Complex.slitPlane,
      D.Z l∉curvedCut (p 1) (supportCut p X) ∧
      coverL (supportH p (sideSign tipUpper)) (supportKappa (sideSign tipUpper))
        (supportLift p (sideSign tipUpper) X D.Z l)=Complex.exp (Complex.log l/2) ∧
      phaseWithRoot (p 0) (p 2) (p 3) (p 4) (p 5) (p 6) (D.Z l)
        (curvedRoot (p 0) (p 1) (supportCut p X) (D.Z l))=
          -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l) := by
  have hS : 0<q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hC : 0<q.C₁ := by linarith only [q.c₁_pos,hCsmall]
  have hExit : 0<q.C₁*ρ := mul_pos hC hρ.1
  have hLU : q.lower≤q.upper := by
    unfold Scales.lower Scales.upper
    linarith only [q.t₀_lt_t₁,q.t₁_lt_S,q.t₀_pos]
  have hDisk : q.upper≤q.S := by
    unfold Scales.upper
    linarith only [q.t₁_lt_S]
  have hEnd := (q.transition_radius hρ).trans hLU
  obtain ⟨hP,_,hBand⟩ :=
    modelSupport_connected_disk_guards (endpointLensUpper tipUpper right)
      hρ.1 q.c₁_pos hC hCsmall hExit le_rfl hEnd hDisk
  exact actual_phase_on_connected_support
    (P := closedBall (0:ℂ) q.S ∩ Complex.slitPlane) q tipUpper right
    hE hX hp hρ hdlo hrLift hVE hDepth hDepthB hDepthG hT hDepthLift hsmall
    Subset.rfl (physical_chart_slit_disk_preconnected hS)
    (fun t ht => hP (hBand t ht)) D DC Ray G hChart hLocal hQ

end
end Nuttall.DeficitI.LensEndpointActualSupportPhase

#print axioms Nuttall.DeficitI.LensEndpointActualSupportPhase.actual_phase_on_full_model_slit
