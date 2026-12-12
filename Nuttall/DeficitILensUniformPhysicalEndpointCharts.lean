import Nuttall.DeficitIPhysicalNestedEndpointCoordinates
import Nuttall.DeficitILensNestedChartActivation
import Nuttall.DeficitILensNestedInwardAxisGraph

/-! The common physical collar scales, chart, and inward axis meet on
one literal inverse and the same right anchor. This is an endpoint
coordinate producer only, not a native contour or representation. -/

noncomputable section

namespace Nuttall.DeficitI.LensCommonCollar

open Complex Set Metric
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointActualLift
open Nuttall.DeficitI.LensEndpointInwardAxis

set_option autoImplicit false

set_option maxHeartbeats 2200000 in
theorem exists_uniform_same_Q_actual_endpoint_charts
    {C E c₁ : ℝ} (hE : 0≤E) (hc₁ : 0<c₁) :
    ∃ (q : Scales) (dlo dhi rLift T mx Acc depth rρ : ℝ),
      0<q.R ∧ 0<dlo ∧ 0<dhi ∧ 0<rLift ∧ 0<rρ ∧ q.c₁=c₁ ∧
      q.V=((8/9:ℝ)*dlo)⁻¹ ∧ q.U=(10/9:ℝ)*dhi ∧ q.my=dhi⁻¹/4 ∧
      q.C₁=max (2*c₁) (2*dhi) ∧ 2*q.c₁≤q.C₁ ∧ 2*dhi≤q.C₁ ∧ q.t₁<T ∧
      q.V*q.S≤depth ∧ depth≤endpointBMin C E ∧ depth≤q.my*(T/2) ∧
      depth≤rLift^2/(2*(1+q.V/q.my)) ∧
      (∀ ρ∈Ioc 0 rρ, ρ∈Ioc 0 q.ρmax ∧ q.c₁*ρ/q.m≤mx*q.t₀/2) ∧
      ∀ {X : ℝ}, RightAnchor C E X →
      ∀ {p : PhaseParameterVector}, p∈saddleParamDomain C E →
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        ∃ D : PhysicalEndpointInverseCertificate (supportTip p σ) (supportChart p σ) q.R q.S dlo dhi q.K,
        let A := supportTip p σ
        let L := supportChart p σ
        let γ := fun t : ℝ => D.Z (-(t:ℂ))
        let v := fun t : ℝ => -D.Z₁ (-(t:ℂ))
        let w := fun t : ℝ => D.Z₂ (-(t:ℂ))
        Chart q A (fun z => L (z-A)) (fun z => deriv L (z-A))
          (fun z => deriv (deriv L) (z-A)) D.Z D.Z₁ σ ∧
        (∀ t∈Icc q.t₀ q.t₁, graphPoint (supportCut p X) (D.Z (-(t:ℂ))).im = D.Z (-(t:ℂ))) ∧
        PhysicalInwardRayData γ v w A σ T mx q.my q.V Acc ∧
        (∃ G : PhysicalInwardGraphCertificate γ v w A σ T mx q.my q.V Acc,
          ∀ y∈Icc 0 (q.my*(T/2)), L (D.Z (-(G.index y:ℂ))-A)= -(G.index y:ℂ)) ∧
        (∀ v∈ball (0:ℂ) rLift, AnalyticAt ℂ (supportPhase p σ) v ∧
          coverL (supportH p σ) (supportKappa σ) v^3= -(3/4:ℂ)*supportPhase p σ v) ∧
        (∀ ξ∈closedBall (0:ℂ) q.R, 0<(chartQ (supportH p σ) ξ).re) := by
  obtain ⟨r,hr,dlo,hdlo,dhi,hdhi,K,hK,rLift,hrLift,Hp⟩ :=
    exists_uniform_nested_actual_endpoint_coordinates (C:=C) hE
  let μ := endpointNegativeRayHorizontalMargin C E
  let T := physicalInwardRadius ((7/8:ℝ)*dlo*r/2) dlo dhi K μ
  let my := dhi⁻¹/4
  let mx := μ*dhi⁻¹/2
  let V := ((8/9:ℝ)*dlo)⁻¹
  let U := (10/9:ℝ)*dhi
  let Acc := physicalInwardAccel dlo K
  obtain ⟨hT,hmx,hmy,hV,hU,depth,hdepth,S,hS,_,_,hVS,hDb,hDG,hDL,HCoordinates⟩ := Hp
  obtain ⟨q,hQr,hQS,hQV,hQmy,hQU,hQK,hQc,hQC,_,hCsmall,hCd,_,hQT,rρ,hrρ,hρguard⟩ :=
    exists_guarded_nested_scales (dhi:=dhi) hr hS hV hmy hU hK.le hT hmx hc₁
  have hqR : 0<q.R := by rwa [hQr]
  have hVQ : q.V = ((8/9:ℝ)*dlo)⁻¹ := hQV
  have hUQ : q.U = (10/9:ℝ)*dhi := hQU
  have hmyQ : q.my = dhi⁻¹/4 := hQmy
  have hVSQ : q.V*q.S ≤ depth := by simpa only [hQV,hQS] using hVS
  have hDGQ : depth ≤ q.my*(T/2) := by simpa only [hQmy] using hDG
  have hDLQ : depth ≤ rLift^2/(2*(1+q.V/q.my)) := by simpa only [hQV,hQmy] using hDL
  refine ⟨q,dlo,dhi,rLift,T,mx,Acc,depth,rρ,hqR,hdlo,hdhi,hrLift,hrρ,hQc,hVQ,hUQ,hmyQ,hQC,
    hCsmall,hCd,hQT,hVSQ,hDb,hDGQ,hDLQ,hρguard,?_⟩
  intro X hX p hp σ hσ
  have DP := (saddleParamDomain_inputs hE hp).1
  have box : p∈Icc (parameterLower C E) (parameterUpper C E) := hp.1
  have lo : parameterLower C E ≤ p := box.1
  have hi : p ≤ parameterUpper C E := box.2
  have hε : p 6≤E := by simpa [parameterUpper] using hi (6:Fin 7)
  have hLam : (1/2:ℝ) ≤ p 5 := by simpa [parameterLower] using lo (5:Fin 7)
  have hLamU : p 5 ≤ (4/3:ℝ) := by simpa [parameterUpper] using hi (5:Fin 7)
  have hbmin : endpointBMin C E ≤ p 1 := by simpa [parameterLower] using lo (1:Fin 7)
  have huMin : endpointUMin C ≤ p 2 := by simpa [parameterLower] using lo (2:Fin 7)
  have hEq : p 3 = p 5*p 4/(2+p 6*p 4) :=
    (eq_div_iff (by positivity [DP.R_pos,DP.eps_nonneg])).mpr hp.2.2.2.2.1
  have hSum : p 2 = p 4-p 3 := by linarith only [DP.R_eq]
  have hSolve : 2/p 4=1+p 6*(Real.log (p 2)+1-C) := by
    have h : 2=p 4*(1+p 6*(Real.log (max (endpointUMin C) (p 2))+1-C)) :=
      hp.2.2.2.2.2
    rw [max_eq_right huMin] at h
    apply (div_eq_iff DP.R_pos.ne').mpr
    simpa only [mul_comm (p 4)] using h
  obtain ⟨D,hRay,hGraph,hY,hDisk,hLocal⟩ :=
    HCoordinates (a:=p 0) (b:=p 1) (u:=p 2) (h:=p 3) (R:=p 4) (lam:=p 5) (ε:=p 6) (σ:=σ)
      DP.a_nonneg DP.b_pos.le DP.u_pos DP.R_pos DP.eps_nonneg hε hLam hLamU
      hσ hEq hSum DP.a_eq DP.b_sq hSolve
  obtain ⟨G,hG⟩ := hGraph
  let A := supportTip p σ
  let L := supportChart p σ
  have hAxis := actual_nested_inward_axis_graph hE hX hp hrLift hVS (hDb.trans hbmin)
    hDG hDL D hRay G hG hLocal
  have hAxis' (t : ℝ) (ht : t∈Icc q.t₀ q.t₁) :
      graphPoint (supportCut p X) (D.Z (-(t:ℂ))).im=D.Z (-(t:ℂ)) :=
    hAxis t ⟨q.t₀_pos.le.trans ht.1, ht.2.trans (q.t₁_lt_S.le.trans_eq hQS)⟩
  have mkChart :
      ∀ (DA : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K),
        ‖DA.Z₁ 0‖/2 ≤ σ*(DA.Z₁ 0).im →
        (∀ z∈closedBall (0:ℂ) q.R, AnalyticAt ℂ L z ∧
          ‖deriv L z‖≤q.U ∧ ‖deriv (deriv L) z‖≤q.K) →
        Chart q A (fun z => L (z-A)) (fun z => deriv L (z-A))
          (fun z => deriv (deriv L) (z-A)) DA.Z DA.Z₁ σ := by
    intro DA hYA hFA
    exact Chart.of_nested_physical_coordinates DA hdhi hσ hVQ hmyQ hYA hFA
  rw [hQr,hQS,hQK,hQU] at mkChart
  have DC := mkChart D hY (fun z hz =>
    ⟨(hDisk z hz).1,(hDisk z hz).2.2.1,(hDisk z hz).2.2.2⟩)
  rw [hQr,hQS,hQK,hQmy,hQV]
  exact ⟨D,DC,hAxis',hRay,⟨G,hG⟩,hLocal,fun ξ hξ => (hDisk ξ hξ).2.1⟩

end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.exists_uniform_same_Q_actual_endpoint_charts
