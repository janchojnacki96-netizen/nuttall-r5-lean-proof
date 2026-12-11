import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensEndpointActualSupportPhase

/-! Exact principal physical phase at a positive-radius point of either
initial oblique. Uses the same calibrated connected support beginning
at that point; no physical circle-hit condition is needed. -/
namespace Nuttall.DeficitI.LensEndpointObliquePhase

open Complex Metric Set
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.LensEndpointActualLift
open Nuttall.DeficitI.LensEndpointActualSupportPhase

noncomputable section

set_option autoImplicit false

theorem actual_initial_oblique_principal_phase_at
    {C E X ρ dlo dhi T mx Acc depth rLift : ℝ}
    {p : PhaseParameterVector} {F₁ F₂ : ℂ→ℂ}
    (q : Scales) (tipUpper right : Bool)
    (hE : 0≤E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hρ : ρ∈Ioc 0 q.ρmax) (hdlo : 0<dlo) (hrLift : 0<rLift)
    (hCsmall : 2*q.c₁≤q.C₁)
    (hVE : q.V=((8/9:ℝ)*dlo)⁻¹)
    (hDepth : q.V*q.S≤depth) (hDepthB : depth≤p 1)
    (hDepthG : depth≤q.my*(T/2)) (hT : q.t₁<T)
    (hDepthLift : depth≤rLift^2/(2*(1+q.V/q.my)))
    (hsmall : q.c₁*ρ/q.m≤mx*q.t₀/2)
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
    {r : ℝ} (hr : r ∈ Ioc 0 (q.C₁*ρ)) :
    let upper := endpointLensUpper tipUpper right
    let l := lensRay upper r
    l ∈ closedBall (0:ℂ) q.S ∧ l ∈ Complex.slitPlane ∧
    l.arg = (if upper then 2*Real.pi/3 else -(2*Real.pi/3)) ∧
    D.Z l ∉ curvedCut (p 1) (supportCut p X) ∧
    phaseWithRoot (p 0) (p 2) (p 3) (p 4) (p 5) (p 6) (D.Z l)
      (curvedRoot (p 0) (p 1) (supportCut p X) (D.Z l)) =
      -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l) := by
  intro upper l
  have hC : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [q.c₁_pos,hCsmall])
  have hLU : q.lower≤q.upper := by
    unfold Scales.lower Scales.upper
    linarith only [q.t₀_lt_t₁,q.t₁_lt_S,q.t₀_pos]
  have hDisk : q.upper≤q.S := by
    unfold Scales.upper
    linarith only [q.t₁_lt_S]
  have hEnd := (q.transition_radius hρ).trans hLU
  let P := modelSupport ρ q.c₁ q.C₁ r q.upper upper
  obtain ⟨hP,hPre,hBand⟩ :=
    modelSupport_connected_disk_guards upper hρ.1 q.c₁_pos hC hCsmall
      hr.1 hr.2 hEnd hDisk
  have hPhase := actual_phase_on_connected_support (P:=P) q tipUpper right
    hE hX hp hρ hdlo hrLift hVE hDepth hDepthB hDepthG hT hDepthLift hsmall
    hP hPre hBand D DC Ray G hChart hLocal hQ
  have hl : l ∈ P := by
    change l∈((lensRay upper '' Icc r (q.C₁*ρ)) ∪
      (lensTransition ρ q.c₁ q.C₁ upper '' Icc (q.C₁*ρ) (2*(q.C₁*ρ)))) ∪
        (lensHorizontal (q.c₁*ρ) upper '' Icc (2*(q.C₁*ρ)) q.upper)
    exact Or.inl (Or.inl ⟨r,⟨le_rfl,hr.2⟩,rfl⟩)
  obtain ⟨hoff,_,hphase⟩ := hPhase l hl
  have hRay : l=lensPoint r upper (Real.pi/3) := by
    simp [l,lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
  have hArg : l.arg=lensAngle upper (Real.pi/3) := by
    rw [hRay]
    exact lensPoint_arg r upper _ hr.1 (by positivity [Real.pi_pos]) le_rfl
  have hAngle : l.arg = (if upper then 2*Real.pi/3 else -(2*Real.pi/3)) := by
    rw [hArg]
    cases upper <;> simp [lensAngle] <;> ring
  exact ⟨(hP hl).1,(hP hl).2,hAngle,hoff,hphase⟩

end
end Nuttall.DeficitI.LensEndpointObliquePhase

#print axioms Nuttall.DeficitI.LensEndpointObliquePhase.actual_initial_oblique_principal_phase_at
