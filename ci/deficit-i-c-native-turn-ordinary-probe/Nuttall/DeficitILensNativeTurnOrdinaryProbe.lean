import Nuttall.DeficitILensNativeTurnAngularSelection
import Nuttall.DeficitILensEndpointActualOriginalSourceClearance

/-! A regular ordinary probe on the actual turning piece:
the same normal path avoids the original physical Mellin
source and selects the correct global two-bank chart label.
The slit-disk cut certificate is passed as its exact first
projection, not re-proved by another phase continuation. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
theorem PhysicalEndpointInverseCertificate.actual_lensTurn_regular_ordinary_probe
    {A : ℂ} {L L₁ L₂ : ℂ→ℂ} {dlo dhi ρ s a b : ℝ} {χ : ℝ→ℝ}
    (q : Scales) (tipUpper right : Bool)
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (DC : Chart q A (fun w => L (w-A)) L₁ L₂ D.Z D.Z₁ (sideSign tipUpper))
    (hTip : A=cartPoint a (sideSign tipUpper*b))
    (hρ : 0<ρ) (hρb : ρ<b) (hSmall : 2*q.c₁≤q.C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hDhi : 2*dhi≤q.C₁)
    (hCap : 2*(q.C₁*ρ)<q.S) (hDepth : q.V*q.S≤b)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) q.R))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane, D.Z l∉curvedCut b χ) :
    let T := D.nativeTurnFrame ρ q.c₁ q.C₁ tipUpper right
    let Ω := lensTurnAngleAtSq ρ q.c₁ q.C₁
    let E : ℝ := if tipUpper then -1 else 1
    let opp := cartPoint a (-sideSign tipUpper*b)
    let P := range (physicalMomentPoint a b χ)
    s∈Ioo 0 T.len →
    T.point s∉P ∧ ρ<‖T.point s-A‖ ∧ ρ<‖T.point s-opp‖ ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ),
      openedLipPhysicalNormal (T.point s) (T.tangent s) (E*1) t∉P ∧
      endpointTwoLipAngularRegion tipUpper Ω (T.normalProbe A L tipUpper s 1 t)=
        (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ),
      openedLipPhysicalNormal (T.point s) (T.tangent s) (E*(-1)) t∉P ∧
      endpointTwoLipAngularRegion tipUpper Ω (T.normalProbe A L tipUpper s (-1) t)=
        (if right then none else some true)) := by
  intro T Ω E opp P hs
  have hC : 0<q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hb : 0<b := hρ.trans hρb
  let N := D.nativeTurnFrame_regular tipUpper right hρ q.c₁_pos hC hSmall hdlo hdhi hCap
  have hs' : s∈Icc 0 T.len := Ioo_subset_Icc_self hs
  let r := T.rad s
  have hr : r∈Icc T.start (2*T.start) := N.inverse_mem hs'
  have hr0 : 0<r := (mul_pos hC hρ).trans_le hr.1
  let l := T.model r
  have hnl : ‖l‖=r := lensPoint_norm r T.side _ hr0.le
  obtain ⟨hSlit,hCone⟩ := lensTransition_slit_left_cone
    (show LensTransitionRange ρ q.c₁ q.C₁ r from ⟨hρ,q.c₁_pos,hC,hSmall,hr.1,hr.2⟩) T.side
  have hl : l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane := by
    refine ⟨?_,hSlit⟩
    rw [mem_closedBall,dist_zero_right,hnl]
    exact hr.2.trans hCap.le
  have hW : T.point s=D.Z l := rfl
  have hClear (τ : ℝ) := DC.opened_lip_normal_off_original_source
    (v:=T.tangent s) hTip hb hDepth hl hCone hW hχ hEnds (hCutSlit l hl) (E*τ)
  have hNormal := D.actual_lensTurn_angular_banks (s:=s) tipUpper right hρ q.c₁_pos hC
    hSmall hdlo hdhi hCap hF hs'
  have hS : 0≤q.S := (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)).le
  obtain ⟨hLower,_⟩ := D.distortion 0 (mem_closedBall_self hS) l hl.1
  have hDpos : 0<(10/9:ℝ)*dhi := mul_pos (by norm_num) hdhi
  have hStrict : ρ<r/((10/9:ℝ)*dhi) := (lt_div_iff₀ hDpos).2 (by
    have H := mul_le_mul_of_nonneg_right hDhi hρ.le
    have Hl : q.C₁*ρ≤r := hr.1
    nlinarith only [H,Hl,mul_pos hρ hdhi])
  have hOwn : ρ<‖T.point s-A‖ := by
    rw [D.zero,sub_zero,hnl] at hLower
    rw [hW]
    exact hStrict.trans_le hLower
  have hUpper := DC.distortion 0 (mem_closedBall_self hS) l hl.1
  have hlS : ‖l‖≤q.S := by simpa only [mem_closedBall,dist_zero_right] using hl.1
  have hNear : ‖T.point s-A‖≤b := by
    rw [hW]
    rw [D.zero,sub_zero] at hUpper
    exact hUpper.trans ((mul_le_mul_of_nonneg_left hlS q.V_pos.le).trans hDepth)
  have hAA : 2*b ≤ ‖A-opp‖ := by
    have HA : |(A-opp).im|=2*b := by
      rw [Complex.sub_im,hTip,cartPoint_im]
      change |sideSign tipUpper*b-(cartPoint a (-sideSign tipUpper*b)).im|=_
      rw [cartPoint_im]
      cases tipUpper
      · simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul,neg_neg,one_mul]
        rw [show -b-b= -(2*b) by ring,abs_neg,abs_of_pos (by positivity)]
      · simp only [sideSign,if_true,one_mul,neg_one_mul]
        rw [show b- -b=2*b by ring,abs_of_pos (by positivity)]
    simpa only [HA] using Complex.abs_im_le_norm (A-opp)
  have hTri : ‖A-opp‖≤‖T.point s-opp‖+‖T.point s-A‖ := by
    rw [show A-opp=(T.point s-opp)-(T.point s-A) by ring]
    exact norm_sub_le _ _
  have hOpp : ρ<‖T.point s-opp‖ := by linarith only [hAA,hNear,hTri,hρb]
  refine ⟨(hClear 1).2.1,hOwn,hOpp,?_,?_⟩
  · filter_upwards [(hClear 1).2.2,hNormal.1] with t ht hu
    exact ⟨ht,hu⟩
  · filter_upwards [(hClear (-1)).2.2,hNormal.2] with t ht hu
    exact ⟨ht,hu⟩

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_lensTurn_regular_ordinary_probe
