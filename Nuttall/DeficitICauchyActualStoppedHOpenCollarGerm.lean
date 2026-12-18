import Nuttall.DeficitICauchyActualStoppedHEndpointModelGerm
import Nuttall.DeficitICauchyActualStoppedEndpointHeightGates

/-! The strict native collar arclength interval maps to the
same open model ray interval. On it the *actual* stopped H
has the constant-angle ordinary collar germ. The endpoints
are left for the finite arclength deletion already in use. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensEndpointActualExit LensHorizontalOverlap
open scoped Topology

set_option autoImplicit false

set_option maxHeartbeats 1450000 in
theorem d8ActualStoppedH_open_collar_constantProfile_germ
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool → ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip right : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hZ : (E tip).chart.Z=D.Z) (hF : ∀ z, F tip z=Lc (z-(E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρE : ∀ k, (E k).ρ=ρ) (hρb : ρ<b)
    (hTips : 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖) (hDepth : Q.V*Q.S≤b)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁)
    (hClear : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀) :
    let j := endpointLensUpper tip right
    let P := (E tip).collar j
    P.stop=Q.C₁*ρ →
    ∀ s∈Ioo 0 P.len,
      d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 (P.point s)]
        (fun z => d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
          (endpointTwoLipAngularRegion tip (fun _ => 2*Real.pi/3) (Lc (z-(E tip).chart.tip))) z) := by
  intro j P hStop s hs
  let t := P.curveIndex s
  let l := lensRay j t
  let A := (E tip).chart.tip
  let v := P.point s
  have hS : s∈Icc 0 P.len := Ioo_subset_Icc_self hs
  have hZero : P.curveIndex 0=P.start := P.regular.inverse_left
  have hEnd : P.curveIndex P.len=P.stop := P.regular.inverse_right
  have hLen : 0≤P.len := hs.1.le.trans hs.2.le
  have hT : t∈Ioo P.start P.stop := by
    have hM : StrictMonoOn P.curveIndex (Icc 0 P.len) := P.regular.inverse_strictMonoOn
    change P.start<P.curveIndex s ∧ P.curveIndex s<P.stop
    rw [←hZero,←hEnd]
    exact ⟨hM ⟨le_rfl,hLen⟩ hS hs.1,hM hS ⟨hLen,le_rfl⟩ hs.2⟩
  have hStart : 0≤P.start := P.start_mem.1
  have ht₀ : 0≤t := hStart.trans hT.1.le
  have hRay (r : ℝ) : (E tip).chart.point j r=D.Z (lensRay j r) := by
    rw [CauchyLensEndpointChart.point,hZ,airyDirection_mul_eq_lensRay]
  have hV : v=D.Z l := by
    change P.point s=D.Z (lensRay j t)
    rw [P.point_index,show P.side=j from (E tip).side j,hRay]
  have hNorm : ‖l‖=t := by
    change ‖lensRay j t‖=t
    rw [←airyDirection_mul_eq_lensRay,norm_mul,cauchyAiryLensDirection_unit,one_mul,
      Complex.norm_of_nonneg ht₀]
  have hCρ : 0<Q.C₁*ρ :=
    mul_pos ((by linarith only [hdhi] : 0<2*dhi).trans_le hC) hρ.1
  have hRadius : ‖l‖<Q.C₁*ρ := by rw [hNorm,←hStop]; exact hT.2
  have hRmax : ‖l‖≤2*(Q.C₁*ρ) := by linarith only [hRadius,hCρ]
  have hCL : Chart Q A (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z D.Z₁ (sideSign tip) := by
    simpa only [hZ] using C
  have hSGeom := d8ActualShortModel_strict_endpoint_band E Q tip hCL hρ hClear hRmax
  have hBall : l∈closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hSGeom.1.le
  have hBand : if tip then d8ActualStoppedLensSeam E Q true<(D.Z l).im
      else (D.Z l).im<d8ActualStoppedLensSeam E Q false := by
    simpa only [hZ] using hSGeom.2
  have hJoin := (E tip).join j
  change (E tip).chart.point P.side P.start =
    cauchyCirclePoint A (E tip).o (E tip).ρ
      (cauchyLensCircleCut (E tip).α (E tip).β ((E tip).node j)) at hJoin
  rw [show P.side=j from (E tip).side j,hRay] at hJoin
  have hExit : ‖D.Z (lensRay j P.start)-A‖=ρ := by
    rw [hJoin,←hρE tip]
    exact cauchyCirclePoint_norm_sub_center (E tip).o_unit (E tip).ρ_pos.le A _
  have hCut : Q.C₁*ρ≤Q.S := by
    have hLow : Q.lower<Q.S := by
      unfold Scales.lower
      linarith only [Q.t₀_pos,Q.t₀_lt_t₁,Q.t₁_lt_S]
    linarith only [Q.transition_radius hρ,hLow,hCρ]
  have hT' : t∈Ioo P.start (Q.C₁*ρ) := by rwa [←hStop]
  have hOwn := actual_open_collar_outside_own_disk D j hdhi hC hρ.1 hCut
    ⟨hStart,hT'.1.le.trans hT'.2.le⟩ hExit hT'
  have hOpp := actual_model_endpoint_outside_opposite_disk C hTips hDepth hρb hBall
  have hOut (k : Bool) : (E k).ρ<‖D.Z l-(E k).chart.tip‖ := by
    rw [hρE]
    by_cases hk : k=tip
    · subst k
      exact hOwn
    · have hk' : k= !tip := Bool.eq_not_iff.mpr hk
      rw [hk']
      exact hOpp
  have hGerm := d8ActualStoppedH_eventually_eq_endpointRaw_of_inverseModel E Q F F₁ F₂
    n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder hSGeom.1 hBand hOut
  have hGermV : d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 v]
      (fun z => d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
        (endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)) z) := by
    simpa only [hV] using hGerm
  have hB : v∈closedBall A Q.R := by rw [hV]; exact ball_subset_closedBall (D.right l hBall).1
  have hEval : F tip v=l := by rw [hF,hV]; exact (D.right l hBall).2
  have hLens : ∀ᶠ z in 𝓝 v, ‖F tip z‖<Q.C₁*ρ :=
    ((C.forward v hB).1.continuousAt.norm.tendsto).eventually
      (Iio_mem_nhds (hEval.symm ▸ hRadius))
  filter_upwards [hGermV,hLens] with z hz hg
  rw [hz,endpointTwoLipAngularRegion_profile_collar hCρ tip hg.le,hF]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_open_collar_constantProfile_germ
