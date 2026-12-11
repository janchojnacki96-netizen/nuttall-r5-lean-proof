import Nuttall.DeficitIActualCollarConformalLipBanks
import Nuttall.DeficitIEndpointTwoLipAngularRegions
import Nuttall.DeficitILensEndpointActualOriginalSourceClearance
import Nuttall.DeficitICauchyLensCollarTurnGap

/-! A true native straight collar ordinary probe: both regular
normal paths agree with the actual fixed-angle two-lip face
classifier in the same B chart, and avoid the original source.
The original circle exit is used to prove strict exterior
placement at an interior native parameter. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1400000 in
theorem CauchyLensEndpointCollar.actual_native_collar_ordinary_probe
    {A : ℂ} {L L₁ L₂ : ℂ→ℂ} {C : CauchyLensEndpointChart}
    {dlo dhi ρ s a b : ℝ} {χ : ℝ→ℝ}
    (q : Scales) (tipUpper right : Bool)
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (DC : Chart q A (fun w => L (w-A)) L₁ L₂ D.Z D.Z₁ (sideSign tipUpper))
    (P : CauchyLensEndpointCollar C ρ)
    (hZ : C.Z=D.Z) (hTip : C.tip=A) (hSide : P.side=endpointLensUpper tipUpper right)
    (hA : A=cartPoint a (sideSign tipUpper*b))
    (hρ : 0<ρ) (hρb : ρ<b) (hStop : P.stop<q.S) (hDepth : q.V*q.S≤b)
    (hs : s∈Ioo 0 P.len)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) q.R))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane, D.Z l∉curvedCut b χ) :
    let X := range (physicalMomentPoint a b χ)
    let Ω : ℝ→ℝ := fun _ => 2*Real.pi/3
    let E : ℝ := if tipUpper then -1 else 1
    let opp := cartPoint a (-sideSign tipUpper*b)
    P.point s∉X ∧ ρ<‖P.point s-A‖ ∧ ρ<‖P.point s-opp‖ ∧
    (∀ᶠ h in 𝓝[>] (0:ℝ),
      let z := openedLipPhysicalNormal (P.point s) (P.velocity s) (E*1) h
      z∉X ∧ endpointTwoLipAngularRegion tipUpper Ω (L (z-A))=
        (if right then some false else none)) ∧
    (∀ᶠ h in 𝓝[>] (0:ℝ),
      let z := openedLipPhysicalNormal (P.point s) (P.velocity s) (E*(-1)) h
      z∉X ∧ endpointTwoLipAngularRegion tipUpper Ω (L (z-A))=
        (if right then none else some true)) := by
  intro X Ω E opp
  have hs' : s∈Icc 0 P.len := Ioo_subset_Icc_self hs
  let r := P.curveIndex s
  have hr : r∈Icc P.start P.stop := P.curveIndex_mem hs'
  have hr0 : 0<r := P.start_pos.trans_le hr.1
  let l := lensPoint r P.side (Real.pi/3)
  have hR : cauchyAiryLensDirection P.side*(r:ℂ)=l := by
    rw [← d8AiryModelRay_eq]
    simp [l,lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
  have hW : P.point s=D.Z l := by
    rw [P.point_index,CauchyLensEndpointChart.point,hZ]
    exact congrArg D.Z hR
  have hnorm : ‖l‖=r := lensPoint_norm r P.side _ hr0.le
  obtain ⟨hSlit,hCone⟩ := lensPoint_slit_left_cone P.side hr0
    (by positivity : 0<Real.pi/3) le_rfl
  have hmod : l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane := by
    refine ⟨?_,hSlit⟩
    rw [mem_closedBall,dist_zero_right,hnorm]
    exact hr.2.trans hStop.le
  have hBase : L (P.point s-A)=l := by rw [hW,(D.right l hmod.1).2]
  have hp : P.point s-A∈ball (0:ℂ) q.R := by
    rw [hW]
    change dist (D.Z l-A) 0<q.R
    rw [dist_zero_right,← dist_eq_norm]
    exact (D.right l hmod.1).1
  let Θ := endpointSignedLipAngle tipUpper right Ω
  have hAarg : l.arg=Θ (‖l‖^2) := by
    rw [show l.arg=lensAngle P.side (Real.pi/3) from
      lensPoint_arg r P.side _ hr0 (by positivity) le_rfl,lensRay_angle,hSide] <;> rfl
  have hLabel := endpointTwoLipAngularRegion_eventually_eq_gap tipUpper right Ω r l
    hSlit (by exact continuousAt_const) (by dsimp [Ω]; positivity) hAarg
  let Z (τ h : ℝ) := L (openedLipPhysicalNormal (P.point s) (P.velocity s) (E*τ) h-A)
  have hNear (τ : ℝ) : Tendsto (Z τ) (𝓝[>] (0:ℝ)) (𝓝 l) := by
    have hc : ContinuousAt (fun z : ℂ => z-A) (P.point s) :=
      (continuous_id.sub continuous_const).continuousAt
    have hT := hc.tendsto.comp
      (openedLipPhysicalNormal_tendsto (P.point s) (P.velocity s) (E*τ))
    have H := (hF _ hp).continuousAt.tendsto.comp hT
    have hFun : (L ∘ ((fun z : ℂ => z-A) ∘
        openedLipPhysicalNormal (P.point s) (P.velocity s) (E*τ)))=Z τ := by
      funext k
      rfl
    rw [hFun,hBase] at H
    exact H
  let ω₀ := Complex.exp (-(((Θ (r^2):ℝ):ℂ)*Complex.I))
  let ω := Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I)
  have hω : ω₀=ω := by
    rw [show ω=Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I) from rfl,
      Complex.ofReal_neg,neg_mul] <;> rfl
  have hBankRaw : P.ConformalPolarSides A L tipUpper right s :=
    CauchyLensEndpointCollar.actual_native_conformal_banks (s:=s) D P tipUpper right
      hZ hSide hStop hs' hF
  have hB : (∀ᶠ h in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
      (rotatedPolarLipGap Θ r (ω₀*Z 1 h))=(if right then some false else none)) ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
      (rotatedPolarLipGap Θ r (ω₀*Z (-1) h))=(if right then none else some true)) :=
    hBankRaw
  rw [hω] at hB
  have hb : 0<b := hρ.trans hρb
  have hClear (τ : ℝ) := DC.opened_lip_normal_off_original_source
    (v:=P.velocity s) hA hb hDepth hmod hCone hW hχ hEnds (hCutSlit l hmod) (E*τ)
  have hStart : P.start<r := by
    apply lt_of_le_of_ne hr.1
    intro H
    have hs₀ := P.len_le_at_index hs'
    change s≤(9/8:ℝ)*‖C.linear‖*(r-P.start) at hs₀
    rw [← H,sub_self,mul_zero] at hs₀
    exact hs.1.not_ge hs₀
  have hOwn : ρ<‖P.point s-A‖ := by
    have H := (C.rayData P.side).radius_strictMono P.start_mem
      (P.curveIndex_local hs') hStart
    change ‖C.point P.side P.start-C.tip‖<‖C.point P.side r-C.tip‖ at H
    rw [P.circle_exit,hTip] at H
    rw [P.point_index]
    exact H
  have hS : 0≤q.S := (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)).le
  have hNearTip : ‖P.point s-A‖≤b := by
    have H := DC.distortion 0 (mem_closedBall_self hS) l hmod.1
    have hlS : ‖l‖≤q.S := by simpa only [mem_closedBall,dist_zero_right] using hmod.1
    rw [D.zero,sub_zero] at H
    rw [hW]
    exact H.trans ((mul_le_mul_of_nonneg_left hlS q.V_pos.le).trans hDepth)
  have hAA : 2*b≤‖A-opp‖ := by
    have H : |(A-opp).im|=2*b := by
      rw [Complex.sub_im,hA,cartPoint_im]
      change |sideSign tipUpper*b-(cartPoint a (-sideSign tipUpper*b)).im|=_
      rw [cartPoint_im]
      cases tipUpper
      · simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul,neg_neg,one_mul]
        rw [show -b-b= -(2*b) by ring,abs_neg,abs_of_pos (by positivity)]
      · simp only [sideSign,if_true,one_mul,neg_one_mul]
        rw [show b- -b=2*b by ring,abs_of_pos (by positivity)]
    simpa only [H] using Complex.abs_im_le_norm (A-opp)
  have hTriangle : ‖A-opp‖≤‖P.point s-opp‖+‖P.point s-A‖ := by
    rw [show A-opp=(P.point s-opp)-(P.point s-A) by ring]
    exact norm_sub_le _ _
  have hOpp : ρ<‖P.point s-opp‖ := by linarith only [hAA,hTriangle,hNearTip,hρb]
  refine ⟨(hClear 1).2.1,hOwn,hOpp,?_,?_⟩
  · filter_upwards [(hClear 1).2.2,(hNear 1).eventually hLabel,hB.1] with t ht hq hr
    exact ⟨ht,hq.trans hr⟩
  · filter_upwards [(hClear (-1)).2.2,(hNear (-1)).eventually hLabel,hB.2] with t ht hq hr
    exact ⟨ht,hq.trans hr⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyLensEndpointCollar.actual_native_collar_ordinary_probe
