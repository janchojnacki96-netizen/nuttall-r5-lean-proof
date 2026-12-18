import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensEndpointActualSupportPhase
import Nuttall.DeficitILensEndpointActualExit
import Nuttall.DeficitILensEndpointInwardAxis

/-!
Local C44 assembly on a single certified physical inverse: negative
axis in the true cut, first physical radius hit, and signed phase
decay throughout the actual three-piece model support of either bank.
This module does not choose scales or construct Mellin/Szegő data.
-/
namespace Nuttall.DeficitI.LensEndpointPhysicalSupport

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
open Nuttall.DeficitI.LensEndpointActualExit
open Nuttall.DeficitI.LensEndpointInwardAxis

noncomputable section

set_option autoImplicit false

/-- A common constant for both banks and all three support pieces. -/
def endpointSupportDecayConstant (V c₁ C₁ : ℝ) : ℝ :=
  min ((4/3:ℝ)/V^(3/2:ℝ)) (lensPhaseConstant c₁ C₁)

theorem endpointSupportDecayConstant_pos {V c₁ C₁ : ℝ}
    (hV : 0<V) (hc : 0<c₁) (hC : 0<C₁) :
    0<endpointSupportDecayConstant V c₁ C₁ :=
  lt_min (div_pos (by norm_num) (Real.rpow_pos_of_pos hV _))
    (lensPhaseConstant_pos _ _ hc hC)

private theorem principal_model_phase_lower
    (upper : Bool) {V ρ c₁ C₁ rExit rEnd : ℝ} {l φ : ℂ}
    (hV : 0<V) (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁)
    (hsmall : 2*c₁≤C₁) (hExit : 0<rExit) (hExitDist : ρ≤V*rExit)
    (hl : l∈modelSupport ρ c₁ C₁ rExit rEnd upper)
    (hφ : φ= -(4/3:ℂ)*l^(3/2:ℂ)) :
    endpointSupportDecayConstant V c₁ C₁*ρ^(3/2:ℝ)≤φ.re := by
  have hD : 0<C₁*ρ := mul_pos hC hρ
  have hpow : 0≤ρ^(3/2:ℝ) := Real.rpow_nonneg hρ.le _
  have hMain : endpointSupportDecayConstant V c₁ C₁*ρ^(3/2:ℝ) ≤
      lensPhaseConstant c₁ C₁*ρ^(3/2:ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hpow
  change l∈((lensRay upper '' Icc rExit (C₁*ρ)) ∪
    (lensTransition ρ c₁ C₁ upper '' Icc (C₁*ρ) (2*(C₁*ρ)))) ∪
      (lensHorizontal (c₁*ρ) upper '' Icc (2*(C₁*ρ)) rEnd) at hl
  rcases hl with hRT | hH
  · rcases hRT with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · have hr₀ : 0<r := hExit.trans_le hr.1
      have hRay : lensRay upper r=lensPoint r upper (Real.pi/3) := by
        simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
      have hArg : (lensRay upper r).arg=lensAngle upper (Real.pi/3) := by
        rw [hRay]
        exact lensPoint_arg r upper _ hr₀ (by positivity [Real.pi_pos]) le_rfl
      have hφR := lens_phase_re (lensRay upper r) φ upper (Real.pi/3) hArg hφ
      have hNorm : ‖lensRay upper r‖=r := by rw [hRay,lensPoint_norm _ _ _ hr₀.le]
      have hSin : Real.sin (3*(Real.pi/3)/2)=1 := by
        rw [show 3*(Real.pi/3)/2=Real.pi/2 by ring,Real.sin_pi_div_two]
      rw [hNorm,hSin,mul_one] at hφR
      have hRV : ρ≤V*r := hExitDist.trans (mul_le_mul_of_nonneg_left hr.1 hV.le)
      have hP := Real.rpow_le_rpow hρ.le hRV (show 0≤(3/2:ℝ) by norm_num)
      rw [Real.mul_rpow hV.le hr₀.le] at hP
      have hVpow : 0<V^(3/2:ℝ) := Real.rpow_pos_of_pos hV _
      have hdiv : ρ^(3/2:ℝ)/V^(3/2:ℝ) ≤ r^(3/2:ℝ) := by
        apply (div_le_iff₀ hVpow).2
        simpa only [mul_comm (r^(3/2:ℝ))] using hP
      calc
        _ ≤ ((4/3:ℝ)/V^(3/2:ℝ))*ρ^(3/2:ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hpow
        _ = (4/3:ℝ)*(ρ^(3/2:ℝ)/V^(3/2:ℝ)) := by ring
        _ ≤ (4/3:ℝ)*r^(3/2:ℝ) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = φ.re := hφR.symm
    · obtain ⟨h0,h1⟩ := (lensCutoff_bounds ρ C₁ r hD).1
      exact hMain.trans (lens_interpolated_phase_lower ρ c₁ C₁ r
        (lensCutoff ρ C₁ r) upper φ hρ hc hC hsmall hr.1 h0 h1 hφ)
  · obtain ⟨r,hr,rfl⟩ := hH
    have hd : C₁*ρ≤r := by linarith only [hD,hr.1]
    have hr₀ : 0<r := hD.trans_le hd
    have hm : 0<c₁*ρ := mul_pos hc hρ
    have hsm := mul_le_mul_of_nonneg_right hsmall hρ.le
    have hmr : c₁*ρ<r := by linarith only [hm,hsm,hd]
    obtain ⟨hβ,_,hβU⟩ := lensBlend_bounds ρ c₁ C₁ r 1 hρ hc hC hsmall hd
      (by norm_num) le_rfl
    rw [lensBlend_one] at hβU
    have he := lensBeta_polar_eq_horizontal (c₁*ρ) r upper hm.le hmr
    have hNorm : ‖lensHorizontal (c₁*ρ) upper r‖=r := by
      rw [←he,lensPoint_norm _ _ _ hr₀.le]
    have hArg : (lensHorizontal (c₁*ρ) upper r).arg=lensAngle upper (Real.arcsin (c₁*ρ/r)) := by
      rw [←he]
      exact lensPoint_arg r upper _ hr₀ hβ hβU
    have hRad : C₁*ρ≤‖lensHorizontal (c₁*ρ) upper r‖ := by rwa [hNorm]
    have hAlpha : Real.arcsin (c₁*ρ/‖lensHorizontal (c₁*ρ) upper r‖)≤
        Real.arcsin (c₁*ρ/r) := by
      simpa only [hNorm] using (le_rfl : Real.arcsin (c₁*ρ/r)≤Real.arcsin (c₁*ρ/r))
    exact hMain.trans (lens_phase_lower _ φ upper (Real.arcsin (c₁*ρ/r)) ρ c₁ C₁
      hρ hc hC hRad hAlpha hβU hArg hφ)

/-- The normalized phase used on the curved cut, not a phase on the
old straight segment or on an independently chosen bank. -/
abbrev physicalSupportPhase (p : PhaseParameterVector) (X : ℝ) (w : ℂ) : ℂ :=
  phaseWithRoot (p 0) (p 2) (p 3) (p 4) (p 5) (p 6) w
    (curvedRoot (p 0) (p 1) (supportCut p X) w)

/-- On one prepared physical endpoint chart, the negative ray is in
the actual cut and either actual bank starts on the physical circle
before reaching the transition. On its full three-piece support the
principal phase has a strict real-part margin with one common
constant; in particular the exponent carries the minus sign. -/
theorem physical_model_support_signed_decay
    {C E X ρ dlo dhi T mx Acc depth rLift : ℝ}
    {p : PhaseParameterVector} {F₁ F₂ : ℂ→ℂ}
    (q : Scales) (tipUpper right : Bool)
    (hE : 0≤E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hρ : ρ∈Ioc 0 q.ρmax) (hdlo : 0<dlo) (hdhi : 0<dhi) (hrLift : 0<rLift)
    (hCsmall : 2*q.c₁≤q.C₁) (hCd : 2*dhi≤q.C₁)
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
    (∀ t∈Icc 0 q.S, D.Z (-(t:ℂ))∈curvedCut (p 1) (supportCut p X)) ∧
    ∃ rExit : ℝ, 0<rExit ∧ rExit<q.C₁*ρ ∧ rExit≤q.S ∧
      ‖D.Z (lensRay (endpointLensUpper tipUpper right) rExit)-
          supportTip p (sideSign tipUpper)‖=ρ ∧
      (∀ t∈Icc 0 q.S, rExit<t →
        ρ<‖D.Z (lensRay (endpointLensUpper tipUpper right) t)-
          supportTip p (sideSign tipUpper)‖) ∧
      ∀ l∈modelSupport ρ q.c₁ q.C₁ rExit q.upper (endpointLensUpper tipUpper right),
        D.Z l∉curvedCut (p 1) (supportCut p X) ∧
        endpointSupportDecayConstant q.V q.c₁ q.C₁*ρ^(3/2:ℝ)≤
          (physicalSupportPhase p X (D.Z l)).re ∧
        ∀ N : ℝ, 0≤N →
          ‖Complex.exp ((-(N:ℝ):ℂ)*physicalSupportPhase p X (D.Z l))‖ ≤
            Real.exp (-(N*endpointSupportDecayConstant q.V q.c₁ q.C₁*ρ^(3/2:ℝ))) := by
  let σ := sideSign tipUpper
  let A := supportTip p σ
  let upper := endpointLensUpper tipUpper right
  let γ := fun t : ℝ => D.Z (-(t:ℂ))
  let v₁ := fun t : ℝ => -D.Z₁ (-(t:ℂ))
  let v₂ := fun t : ℝ => D.Z₂ (-(t:ℂ))
  have hParams := saddleParamDomain_inputs hE hp
  have haX : p 0<X := by linarith only [hParams.2.1,hX.1,endpointRMax_pos C]
  have hχ (y : ℝ) (hy : y∈Icc 0 depth) : G.X y=supportCut p X (σ*p 1-σ*y) :=
    inwardGraph_eq_closedZeroCoordinate hParams.1 DC.sign q.my_pos q.V_pos hrLift haX
      (hX.2 p hp) hDepthB hDepthG hDepthLift Ray.anchor G
      (fun z hz => (hLocal z hz).2) hChart y hy
  have hRG :
      ∃ (R' : PhysicalInwardRayData γ v₁ v₂ A σ T mx q.my ((8/9:ℝ)*dlo)⁻¹ Acc)
        (G' : PhysicalInwardGraphCertificate γ v₁ v₂ A σ T mx q.my ((8/9:ℝ)*dlo)⁻¹ Acc),
        G'.X=G.X := by
    rw [←hVE]
    exact ⟨Ray,G,rfl⟩
  obtain ⟨R',G',hG⟩ := hRG
  have hAxis : ∀ t∈Icc 0 q.S, D.Z (-(t:ℂ))∈curvedCut (p 1) (supportCut p X) :=
    actual_inward_axis_mem_curvedCut D R' G' (by rwa [←hVE]) hDepthB hDepthG
      (fun y hy => by rw [hG]; exact hχ y hy)
  have hC : 0<q.C₁ := by linarith only [hdhi,hCd]
  have hD := mul_pos hC hρ.1
  have hLU : q.lower≤q.upper := by
    unfold Scales.lower Scales.upper
    linarith only [q.t₀_lt_t₁,q.t₁_lt_S,q.t₀_pos]
  have hDisk : q.upper≤q.S := by
    unfold Scales.upper
    linarith only [q.t₁_lt_S]
  have hEnd := (q.transition_radius hρ).trans hLU
  have hCut : q.C₁*ρ≤q.S :=
    (show q.C₁*ρ≤2*(q.C₁*ρ) by linarith only [hD]).trans (hEnd.trans hDisk)
  obtain ⟨rExit,hExit₀,hExit,hExitDisk,_,hCircle,_,hAfter,_⟩ :=
    physical_lens_ray_first_exit D upper hdhi hCd hρ.1 hCut
  let P := modelSupport ρ q.c₁ q.C₁ rExit q.upper upper
  obtain ⟨hP,hPre,hBand⟩ :=
    modelSupport_connected_disk_guards upper hρ.1 q.c₁_pos hC hCsmall
      hExit₀ hExit.le hEnd hDisk
  have hPhase := actual_phase_on_connected_support (P:=P) q tipUpper right
    hE hX hp hρ hdlo hrLift hVE hDepth hDepthB hDepthG hT hDepthLift hsmall
    hP hPre hBand D DC Ray G hChart hLocal hQ
  have hExitDist : ρ≤q.V*rExit := by
    have hS : 0≤q.S := hD.le.trans hCut
    have H := DC.distortion 0 (mem_closedBall_self hS) (lensRay upper rExit) hExitDisk
    have hn : ‖lensRay upper rExit‖=rExit := by
      have hRay : lensRay upper rExit=lensPoint rExit upper (Real.pi/3) := by
        simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
      rw [hRay,lensPoint_norm _ _ _ hExit₀.le]
    rwa [D.zero,sub_zero,hCircle,hn] at H
  refine ⟨hAxis,rExit,hExit₀,hExit,hExit.le.trans hCut,hCircle,hAfter,?_⟩
  intro l hl
  obtain ⟨hOff,_,hEq⟩ := hPhase l hl
  have hl₀ : l≠0 := (Complex.mem_slitPlane_iff.mp (hP hl).2).elim
    (fun h hz => by simp [hz] at h) (fun h hz => h (by simp [hz]))
  have hφ : physicalSupportPhase p X (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ) := by
    simpa only [physicalSupportPhase,Complex.cpow_def_of_ne_zero hl₀,mul_comm (Complex.log l)]
      using hEq
  have hLower := principal_model_phase_lower upper q.V_pos hρ.1 q.c₁_pos hC
    hCsmall hExit₀ hExitDist hl hφ
  refine ⟨hOff,hLower,?_⟩
  intro N hN
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  exact Real.exp_le_exp.mpr (by
    have hn := mul_le_mul_of_nonneg_left hLower hN
    nlinarith only [hn])

end

#print axioms Nuttall.DeficitI.LensEndpointPhysicalSupport.endpointSupportDecayConstant_pos
#print axioms Nuttall.DeficitI.LensEndpointPhysicalSupport.physical_model_support_signed_decay

end Nuttall.DeficitI.LensEndpointPhysicalSupport
