import Nuttall.DeficitIPhysicalChartTargetRestriction
import Nuttall.DeficitIPhysicalChartOutwardAxis
import Nuttall.DeficitIPhysicalChartInwardCollar
import Nuttall.DeficitIUniformLiftedPhase

/-! Prepare one common small inverse target for both real physical
tips. The inward ray/graph lives on its original larger inverse
domain, and the very same inverse arrays are retained on the small
target. This is not yet the full lens Chart/Scales record. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Metric Set
open AnalyticEndpointChart EndpointPositivity PhaseGraphSlope PhysicalPhaseAdapter EndpointPhaseFTC
open scoped ComplexConjugate

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
theorem exists_uniform_nested_actual_endpoint_coordinates {C E : ℝ} (hE : 0 ≤ E) :
    ∃ r > 0, ∃ dlo > 0, ∃ dhi > 0, ∃ K > 0, ∃ rLift > 0,
      let S₀ := (7/8:ℝ)*dlo*r/2
      let μ := endpointNegativeRayHorizontalMargin C E
      let T := physicalInwardRadius S₀ dlo dhi K μ
      let mx := μ*dhi⁻¹/2
      let my := dhi⁻¹/4
      let V := ((8/9:ℝ)*dlo)⁻¹
      let U := (10/9:ℝ)*dhi
      let Acc := physicalInwardAccel dlo K
      0 < T ∧ 0 < mx ∧ 0 < my ∧ 0 < V ∧ 0 < U ∧
      ∃ depth > 0, ∃ S > 0,
      S < S₀ ∧ S ≤ T/2 ∧ V*S ≤ depth ∧ depth ≤ endpointBMin C E ∧
      depth ≤ my*(T/2) ∧ depth ≤ rLift^2/(2*(1+V/my)) ∧
      ∀ {a b u h R lam ε σ : ℝ},
        0≤a → 0≤b → 0<u → 0<R → 0≤ε → ε≤E →
        (1/2:ℝ)≤lam → lam≤4/3 → (σ=1 ∨ σ= -1) →
        h = lam*R/(2+ε*R) → u=R-h → a=u-h → b^2=4*u*h →
        2/R = 1+ε*(Real.log u+1-C) →
        let A := endpointPoint a b σ
        let f := 2*(A-(a:ℂ))
        let B₀ := endpointFactor b σ
        let H := endpointH f B₀ (fun ξ => phaseM u h R ε (A+ξ))
        let k := (σ:ℂ)*(Real.pi:ℂ)*I
        let L := chartL H k
        let Φ := physicalLocalPhase a u h R lam ε A f B₀
        ∃ D : PhysicalEndpointInverseCertificate A L r S dlo dhi K,
          let γ := fun t : ℝ => D.Z (-(t:ℂ))
          let v := fun t : ℝ => -D.Z₁ (-(t:ℂ))
          let w := fun t : ℝ => D.Z₂ (-(t:ℂ))
          PhysicalInwardRayData γ v w A σ T mx my V Acc ∧
          (∃ G : PhysicalInwardGraphCertificate γ v w A σ T mx my V Acc,
            ∀ y ∈ Icc 0 (my*(T/2)), L (D.Z (-(G.index y:ℂ))-A) = -(G.index y:ℂ)) ∧
          (‖D.Z₁ 0‖/2 ≤ σ*(D.Z₁ 0).im) ∧
          (∀ z ∈ closedBall (0:ℂ) r,
            AnalyticAt ℂ L z ∧ 0 < (chartQ H z).re ∧
              ‖deriv L z‖ ≤ U ∧ ‖deriv (deriv L) z‖ ≤ K) ∧
          (∀ v ∈ ball (0:ℂ) rLift,
            AnalyticAt ℂ Φ v ∧ coverL H k v^3 = -(3/4:ℂ)*Φ v) := by
  obtain ⟨r,hr,dlo,hdlo,K,hK,hForward⟩ := endpointPhysicalChart_uniformInput (C:=C) hE
  obtain ⟨rLift,hrLift,hLift⟩ := physicalEndpointLiftedPhase_uniform (C:=C) hE
  let dhi := endpointChartUpper C E
  have hdhi : 0<dhi := endpointChartUpper_pos C E
  refine ⟨r,hr,dlo,hdlo,dhi,hdhi,K,hK,rLift,hrLift,?_⟩
  intro S₀ μ T mx my V U Acc
  have hS₀ : 0<S₀ := by dsimp [S₀]; positivity
  have hμ : 0<μ := endpointNegativeRayHorizontalMargin_pos hE
  have hT : 0<T := by dsimp [T,physicalInwardRadius,physicalInwardAccel]; positivity
  have hmx : 0<mx := by dsimp [mx]; positivity
  have hmy : 0<my := by dsimp [my]; positivity
  have hV : 0<V := by dsimp [V]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  obtain ⟨depth,hdepth,S,hS,hSS,hST,hVS,hDb,hDG,hDL⟩ :=
    exists_physical_endpoint_nested_target hS₀ hV hmy hT hrLift (endpointBMin_pos hE)
  refine ⟨hT,hmx,hmy,hV,hU,depth,hdepth,S,hS,hSS,hST,hVS,hDb,hDG,hDL,?_⟩
  intro a b u h R lam ε σ ha hb hu hR he heE hlam hlamU hσ hEq hSum hab hb₂ hg A f B₀ H k L Φ
  obtain ⟨hRlo,_,huLo,_,hhLo,_,hbLo,hbHi⟩ :=
    endpointSaddle_box hR hu hb he heE hlam hlamU hEq hSum hb₂ hg
  have hh : 0≤h := (endpointHMin_pos hE).le.trans hhLo
  have hcenter : ‖deriv L 0‖≤dhi :=
    endpointPhysicalChart_deriv_upper hE ha hu hh hR he heE hσ hRlo huLo hbLo hbHi
  obtain ⟨hL0,hLo,hDisk⟩ :=
    hForward ha hb hu hR he heE hlam hlamU hσ hEq hSum hab hb₂ hg
  obtain ⟨D₀⟩ :=
    physicalEndpointInverse_of_forward (A:=A) hr hdlo hL0 hLo hcenter
      (fun z hz => ⟨(hDisk z hz).1,(hDisk z hz).2.2⟩)
  let D : PhysicalEndpointInverseCertificate A L r S dlo dhi K := D₀.restrictTarget hSS.le
  have hcenterData :=
    physicalEndpointInverseCertificate_inward_uniform (C:=C) hE ha hb hu hR he heE
      hlam hlamU hσ hEq hSum hab hb₂ hg D₀
  have hx : μ*dhi⁻¹ ≤ (-D₀.Z₁ 0).re := hcenterData.2.2.2.1
  have hy : ‖D₀.Z₁ 0‖/2 ≤ (((starRingEnd ℂ) (-((σ:ℂ)*I)))*(-D₀.Z₁ 0)).re :=
    hcenterData.2.2.2.2
  have hy' : ‖D₀.Z₁ 0‖/2 ≤ (((starRingEnd ℂ) (-(σ:ℂ)*I))*(-D₀.Z₁ 0)).re := by
    simpa only [neg_mul] using hy
  have hRay :=
    physicalEndpointInverseCertificate_inward_ray D₀ hS₀ hdlo hdhi hK.le hμ hσ hx hy'
  have hGraph :=
    physicalEndpointInverseCertificate_inward_graph D₀ hS₀ hdlo hdhi hK.le hμ hσ hx hy
  have hY : ‖D.Z₁ 0‖/2 ≤ σ*(D.Z₁ 0).im := hy'.trans_eq (by
    change _ = σ*(D₀.Z₁ 0).im
    simp [Complex.mul_re,Complex.mul_im,Complex.neg_re])
  refine ⟨D,hRay,hGraph,hY,?_,?_⟩
  · intro z hz
    obtain ⟨hAn,hQ,hKz,hRel⟩ := hDisk z hz
    have htri : ‖deriv L z‖ ≤ ‖deriv L z-deriv L 0‖+‖deriv L 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (deriv L z-deriv L 0) (deriv L 0)
    have hCap : ‖deriv L z‖ ≤ U := by
      change ‖deriv L z‖ ≤ (10/9:ℝ)*dhi
      linarith only [htri,hRel,hcenter]
    exact ⟨hAn,hQ,hCap,hKz⟩
  · intro v hv
    have h := (hLift ha hb hu hR he heE hlam hlamU hσ hEq hSum hab hb₂ hg).2 v hv
    exact ⟨h.1,h.2.2.2.2⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_uniform_nested_actual_endpoint_coordinates
