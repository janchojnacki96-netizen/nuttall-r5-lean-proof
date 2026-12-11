import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensEndpointActualSupportPhase
import Mathlib.Analysis.Convex.PathConnected

/-! Carry the established *actual* collar branch to the whole
slit model disk of that same inverse. Thus the circle wedge and
its genuine varying reference use one and the same principal cube.
This is not a contour, matching norm, or global representation. -/
namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.AnalyticEndpointChart Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.PhaseGraphSlope Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensActualEndpointSupport Nuttall.DeficitI.LensEndpointActualLift
open Nuttall.DeficitI.LensEndpointActualSupportPhase

noncomputable section

set_option autoImplicit false

/-- A positive real center sees the whole principal slit disk by
straight segments. The puncture and the negative ray are excluded,
even at the boundary of the closed chart disk. -/
theorem closedModelBall_slit_isPreconnected {S : ℝ} (hS : 0<S) :
    IsPreconnected (closedBall (0:ℂ) S ∩ Complex.slitPlane) := by
  let r := S/2
  have hr : 0<r := div_pos hS (by norm_num)
  have hrS : r≤S := by dsimp [r]; linarith only [hS]
  have hBall : (r:ℂ)∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg hr.le]
    exact hrS
  have hCenter : (r:ℂ)∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hr))
  have hSlit : StarConvex ℝ (r:ℂ) Complex.slitPlane := by
    intro z hz a b ha hb hab
    by_cases hb₀ : b=0
    · subst b
      have ha₁ : a=1 := by simpa only [add_zero] using hab
      simpa only [ha₁,one_smul,zero_smul,add_zero] using hCenter
    have hb' : 0<b := lt_of_le_of_ne hb (fun h => hb₀ h.symm)
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    rcases hz with hz|hz
    · left
      have h : 0<a*r+b*z.re := add_pos_of_nonneg_of_pos (mul_nonneg ha hr.le) (mul_pos hb' hz)
      simpa only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero] using h
    · right
      have h : b*z.im≠0 := mul_ne_zero hb₀ hz
      simpa only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_mul,add_zero,zero_add] using h
  have hStar : StarConvex ℝ (r:ℂ) (closedBall (0:ℂ) S) :=
    (convex_closedBall (0:ℂ) S) hBall
  exact ((hStar.inter hSlit).isPathConnected ⟨hBall,hCenter⟩).isConnected.isPreconnected

/-- One previously checked same-chart physical anchor determines the
branch throughout the principal slit disk, not just on the actual
lens lips. Both tip signs use the original parameter vector and
the same D/chart and inward graph. -/
theorem actual_phase_on_full_slit_model_disk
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
    ∀ l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane,
      D.Z l∉curvedCut (p 1) (supportCut p X) ∧
      phaseWithRoot (p 0) (p 2) (p 3) (p 4) (p 5) (p 6) (D.Z l)
        (curvedRoot (p 0) (p 1) (supportCut p X) (D.Z l))=
          -(4/3:ℂ)*l^(3/2:ℂ) := by
  let upper := endpointLensUpper tipUpper right
  have hS : 0<q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hC : 0<q.C₁ := by linarith only [q.c₁_pos,hCsmall]
  have hCρ := mul_pos hC hρ.1
  let r₀ := q.C₁*ρ/2
  have hr₀ : 0<r₀ := div_pos hCρ (by norm_num)
  have hr₁ : r₀≤q.C₁*ρ := by dsimp [r₀]; linarith only [hCρ]
  have hLU : q.lower≤q.upper := by
    unfold Scales.lower Scales.upper
    linarith only [q.t₀_lt_t₁,q.t₁_lt_S,q.t₀_pos]
  have hDisk : q.upper≤q.S := by
    unfold Scales.upper
    linarith only [q.t₁_lt_S]
  have hEnd := (q.transition_radius hρ).trans hLU
  obtain ⟨hP,_,hBand⟩ :=
    modelSupport_connected_disk_guards upper hρ.1 q.c₁_pos hC hCsmall hr₀ hr₁ hEnd hDisk
  let P := closedBall (0:ℂ) q.S ∩ Complex.slitPlane
  have hBand' (t : ℝ) (ht : t∈Icc (2*(q.C₁*ρ)) q.upper) :
      lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) t∈P :=
    hP (hBand t ht)
  have hPhase := actual_phase_on_connected_support (P:=P) q tipUpper right
    hE hX hp hρ hdlo hrLift hVE hDepth hDepthB hDepthG hT hDepthLift hsmall
    Subset.rfl (closedModelBall_slit_isPreconnected hS) hBand' D DC Ray G hChart hLocal hQ
  intro l hl
  obtain ⟨hOff,_,hEq⟩ := hPhase l hl
  have hl₀ : l≠0 := Complex.slitPlane_ne_zero hl.2
  refine ⟨hOff,?_⟩
  simpa only [Complex.cpow_def_of_ne_zero hl₀,mul_comm (Complex.log l)] using hEq

end

#print axioms Nuttall.DeficitI.closedModelBall_slit_isPreconnected
#print axioms Nuttall.DeficitI.actual_phase_on_full_slit_model_disk

end Nuttall.DeficitI
