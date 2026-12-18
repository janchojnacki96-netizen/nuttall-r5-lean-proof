import Nuttall.DeficitILensEndpointActualLift
import Nuttall.DeficitILensEndpointSupportBranch
import Nuttall.DeficitILensEndpointCollarAnchor

/-!
The normalized physical phase on a preconnected model support.
This combines the same-chart lift, the actual horizontal collar
anchor, and the separate connected-support branch theorem.
It does not construct the model support, assert lens coverage on
other pieces, or apply any jump or seam estimate.
-/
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
open Nuttall.DeficitI.LensEndpointSupportBranch

noncomputable section

set_option autoImplicit false

/-- The only geometric inputs on P are its inverse-domain and slit
membership, preconnectedness, and inclusion of the actual horizontal
collar band. All occurrences of Z in the conclusion are from D.
Changing the scale index of G preserves its actual index function. -/
theorem actual_phase_on_connected_support
    {C E X ρ dlo dhi T mx Acc depth rLift : ℝ}
    {p : PhaseParameterVector} {P : Set ℂ} {F₁ F₂ : ℂ→ℂ}
    (q : Scales) (tipUpper right : Bool)
    (hE : 0≤E) (hX : RightAnchor C E X) (hp : p∈saddleParamDomain C E)
    (hρ : ρ∈Ioc 0 q.ρmax) (hdlo : 0<dlo) (hrLift : 0<rLift)
    (hVE : q.V=((8/9:ℝ)*dlo)⁻¹)
    (hDepth : q.V*q.S≤depth) (hDepthB : depth≤p 1)
    (hDepthG : depth≤q.my*(T/2)) (hT : q.t₁<T)
    (hDepthLift : depth≤rLift^2/(2*(1+q.V/q.my)))
    (hsmall : q.c₁*ρ/q.m≤mx*q.t₀/2)
    (hP : P⊆closedBall (0:ℂ) q.S ∩ Complex.slitPlane)
    (hPre : IsPreconnected P)
    (hBand : ∀ t∈Icc (2*(q.C₁*ρ)) q.upper,
      lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) t∈P)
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
    ∀ l∈P,
      D.Z l∉curvedCut (p 1) (supportCut p X) ∧
      coverL (supportH p (sideSign tipUpper)) (supportKappa (sideSign tipUpper))
        (supportLift p (sideSign tipUpper) X D.Z l)=Complex.exp (Complex.log l/2) ∧
      phaseWithRoot (p 0) (p 2) (p 3) (p 4) (p 5) (p 6) (D.Z l)
        (curvedRoot (p 0) (p 1) (supportCut p X) (D.Z l))=
          -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l) := by
  let σ := sideSign tipUpper
  let A := supportTip p σ
  let γ := fun t : ℝ => D.Z (-(t:ℂ))
  let v₁ := fun t : ℝ => -D.Z₁ (-(t:ℂ))
  let v₂ := fun t : ℝ => D.Z₂ (-(t:ℂ))
  let H := supportH p σ
  let κ := supportKappa σ
  let v := supportLift p σ X D.Z
  let Φ := supportPhase p σ
  have hσ : σ=1 ∨ σ= -1 := DC.sign
  have hS : 0<q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hSlit : P⊆Complex.slitPlane := fun _ hl => (hP hl).2
  have hBox := saddleParamDomain_inputs hE hp
  have haX : p 0<X := by linarith only [hBox.2.1,hX.1,endpointRMax_pos C]
  have hlDepth : q.S/((8/9:ℝ)*dlo)≤depth := by
    rw [div_eq_mul_inv,←hVE,mul_comm]
    exact hDepth
  have hlDepthLift : depth≤rLift^2/(2*(1+((8/9:ℝ)*dlo)⁻¹/q.my)) := by
    rw [←hVE]
    exact hDepthLift
  have hGnorm :
      ∃ G' : PhysicalInwardGraphCertificate γ v₁ v₂ A σ T mx q.my ((8/9:ℝ)*dlo)⁻¹ Acc,
        G'.index=G.index := by
    rw [←hVE]
    exact ⟨G,rfl⟩
  obtain ⟨G',hIndex⟩ := hGnorm
  have hChart' (y : ℝ) (hy : y∈Icc 0 (q.my*(T/2))) :
      supportChart p σ (D.Z (-(G'.index y:ℂ))-A)= -(G'.index y:ℂ) := by
    rw [hIndex]
    exact hChart y hy
  obtain ⟨hv,hΦ,hData⟩ :=
    actual_offcut_support_lift hE hX hp hσ hS hdlo q.my_pos hrLift hDepthB hDepthG
      hlDepth hlDepthLift hP D G' hChart' hLocal
  obtain ⟨t,ht,hCollar⟩ :=
    same_collar_bank_anchor q tipUpper right hBox.1 hρ haX (hX.2 p hp) hrLift
      hDepth hDepthB hDepthG hT hDepthLift hsmall DC Ray G hChart
      (fun w hw => (hLocal w hw).2) hQ
  obtain ⟨_,_,_,_,_,_,_,hRoot,_⟩ := hCollar
  let l₀ := lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) t
  have hl₀ : l₀∈P := hBand t ht
  have hAnchorEq : coverL H κ (v l₀)=Complex.exp (Complex.log l₀/2) := hRoot
  have hArg : l₀.arg<Real.pi := by
    apply (Complex.arg_lt_pi_iff).2
    exact (Complex.mem_slitPlane_iff.1 (hSlit hl₀)).imp le_of_lt id
  have hAnchor : 0<(coverL H κ (v l₀)).re := by
    rw [hAnchorEq,Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
    exact ⟨by linarith only [Complex.neg_pi_lt_arg l₀],by linarith only [hArg]⟩
  have hSq (l : ℂ) (hl : l∈P) : chartL H κ ((v l)^2)=l :=
    (hData l hl).2.2.2.1
  have hCube (l : ℂ) (hl : l∈P) : coverL H κ (v l)^3= -(3/4:ℂ)*Φ (v l) :=
    (hData l hl).2.2.2.2.1
  have hPhase :=
    connected_support_principal_cover hPre hSlit hv hΦ hSq hCube hl₀ hAnchor
  intro l hl
  exact ⟨(hData l hl).1,(hPhase l hl).2.1,
    (hData l hl).2.2.2.2.2.trans (hPhase l hl).2.2⟩

end

#print axioms Nuttall.DeficitI.LensEndpointActualSupportPhase.actual_phase_on_connected_support

end Nuttall.DeficitI.LensEndpointActualSupportPhase
