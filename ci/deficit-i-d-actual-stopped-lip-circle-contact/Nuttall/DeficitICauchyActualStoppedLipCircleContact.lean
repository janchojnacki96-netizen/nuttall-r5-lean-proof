import Nuttall.DeficitILensOwnModelCircleContact
import Nuttall.DeficitILensOpenedRemainderHeight
import Nuttall.DeficitICauchyLensCollarTurnGap

/-! Tie the existing C circle contacts to the exact same native D
exit and multipart stopped lip, without introducing a second node. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

/-- Restate the already verified own-model singleton with the
unique actual radius stored by the native endpoint-frame producer. -/
theorem CauchyLensEndpointAssemblyData.modelSupport_circle_eq_nativeExit
    (E : CauchyLensEndpointAssemblyData)
    {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ stop rNative : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hdhi : 0 < dhi) (hc₁ : 0 < c₁) (hSmall : 2*c₁ ≤ C₁) (hC : 2*dhi ≤ C₁)
    (hStop : stop ≤ S) (hCut : 2*(C₁*E.ρ) ≤ stop) (bank : Bool)
    (hNative : rNative ∈ Icc 0 S ∧ ‖D.Z (lensRay bank rNative)-E.chart.tip‖ = E.ρ) :
    (D.Z '' modelSupport E.ρ c₁ C₁ rNative stop bank) ∩
      {w : ℂ | ‖w-E.chart.tip‖ = E.ρ} = {D.Z (lensRay bank rNative)} := by
  obtain ⟨r,hr₀,hrCut,H⟩ := E.modelSupport_circle_eq_singleton D
    hdhi hc₁ hSmall hC hStop hCut bank
  have hrS : r ∈ Icc 0 S := by
    refine ⟨hr₀.le,?_⟩
    linarith only [hr₀,hrCut,hStop,hCut]
  have hrIn : D.Z (lensRay bank r) ∈
      (D.Z '' modelSupport E.ρ c₁ C₁ r stop bank) ∩ {w : ℂ | ‖w-E.chart.tip‖ = E.ρ} := by
    rw [H]
    exact mem_singleton _
  have hL : 0 ≤ S := hNative.1.1.trans hNative.1.2
  have hA : D.Z₁ 0 ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  have Q := cauchyLensRayData_of_chart hL hA (cauchyAiryLensDirection_unit bank) D.zero
    (fun w hw => (D.first w hw).1) D.relativeFirst
  have hrEq : r = rNative := by
    apply Q.radius_strictMono.injOn hrS hNative.1
    change ‖D.Z (cauchyAiryLensDirection bank*(r : ℂ))-E.chart.tip‖ =
      ‖D.Z (cauchyAiryLensDirection bank*(rNative : ℂ))-E.chart.tip‖
    rw [← d8AiryModelRay_eq,← d8AiryModelRay_eq]
    exact hrIn.2.trans hNative.2.symm
  simpa only [hrEq] using H

/-- A full clipped lip with its literal height middle (possibly a
multipart blend) meets this physical circle exactly at the same
native exit as its own endpoint frame. The other endpoint chart
and the middle are excluded by genuine nonoverlapping bounds. -/
theorem d8ActualStoppedLip_circle_eq_nativeExit
    {q : Scales} (E : CauchyLensEndpointAssemblyData)
    {F : ℂ → ℂ} {R dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R q.S dlo dhi K)
    {B : ℂ} {Fopp F₁ F₂ Zopp Zopp₁ : ℂ → ℂ} {σ b yL yU rNative rOpp endOwn endOpp : ℝ}
    (DOpp : Chart q B Fopp F₁ F₂ Zopp Zopp₁ σ) {G : ℝ → ℝ}
    (ownBank oppBank : Bool)
    (hTips : 2*b ≤ ‖E.chart.tip-B‖) (hDepth : q.V*q.S ≤ b)
    (hTip : E.chart.tip.im = b ∨ E.chart.tip.im = -b)
    (hMid : Icc yL yU ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀))
    (hρ₁ : E.ρ < q.my*q.t₀) (hρ₂ : E.ρ < b)
    (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁) (hC : 2*dhi ≤ q.C₁)
    (hOwnEnd : endOwn ≤ q.S) (hOwnCut : 2*(q.C₁*E.ρ) ≤ endOwn)
    (hOpp₀ : 0 < rOpp) (hOppStart : rOpp ≤ q.C₁*E.ρ)
    (hOppEnd : endOpp ≤ q.S) (hOppCut : 2*(q.C₁*E.ρ) ≤ endOpp)
    (hNative : rNative ∈ Icc 0 q.S ∧ ‖D.Z (lensRay ownBank rNative)-E.chart.tip‖ = E.ρ) :
    (((D.Z '' modelSupport E.ρ q.c₁ q.C₁ rNative endOwn ownBank) ∪
      (Zopp '' modelSupport E.ρ q.c₁ q.C₁ rOpp endOpp oppBank)) ∪ (graphPoint G '' Icc yL yU)) ∩
      {w : ℂ | ‖w-E.chart.tip‖ = E.ρ} = {D.Z (lensRay ownBank rNative)} := by
  have hOwn := E.modelSupport_circle_eq_nativeExit D hdhi q.c₁_pos hSmall hC
    hOwnEnd hOwnCut ownBank hNative
  have hC₀ : 0 < q.C₁ := by linarith only [hdhi,hC]
  have hOppDisk := (modelSupport_connected_disk_guards oppBank E.ρ_pos q.c₁_pos hC₀ hSmall
    hOpp₀ hOppStart hOppCut hOppEnd).1
  have hY (y : ℝ) (hy : y ∈ Icc yL yU) : q.my*q.t₀ ≤ ‖graphPoint G y-E.chart.tip‖ := by
    have hy' := hMid hy
    have hI : (graphPoint G y).im = y := by simp [graphPoint,Complex.mul_im]
    rcases hTip with ht|ht
    · have H := Complex.im_le_norm (E.chart.tip-graphPoint G y)
      rw [Complex.sub_im,ht,hI,norm_sub_rev] at H
      linarith only [hy'.2,H]
    · have H := Complex.im_le_norm (graphPoint G y-E.chart.tip)
      rw [Complex.sub_im,ht,hI] at H
      linarith only [hy'.1,H]
  ext z
  constructor
  · rintro ⟨hUnion,hCircle⟩
    rcases hUnion with (hF|⟨p,hp,rfl⟩)|⟨y,hy,rfl⟩
    · rw [← hOwn]
      exact ⟨hF,hCircle⟩
    · exact False.elim ((ne_of_gt
        (actual_opposite_lip_chart_away_from_circle DOpp hTips hDepth (hOppDisk hp).1 hρ₂)) hCircle)
    · exact False.elim ((ne_of_gt (hρ₁.trans_le (hY y hy))) hCircle)
  · intro hz
    rw [← hOwn] at hz
    exact ⟨Or.inl (Or.inl hz.1),hz.2⟩

end Nuttall.DeficitI
