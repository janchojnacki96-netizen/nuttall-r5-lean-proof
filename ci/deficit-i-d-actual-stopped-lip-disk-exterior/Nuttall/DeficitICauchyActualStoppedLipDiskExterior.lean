import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitILensEndpointActualExit
import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensOpenedRemainderHeight

/-! The literal stopped lip (true collars, turn, parallel, and true-height
middle) is outside each open disk. This preserves the exact chosen stops;
there is no subtraction of hidden artificial arc lengths. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open LensCommonCollar LensHorizontalOverlap LensEndpointAngles LensEndpointActualExit
open LensActualEndpointSupport

noncomputable section
set_option autoImplicit false

/-- The own collar stays after its unique first exit. The transition and
horizontal parts lie farther out by the same physical chart distortion as in
the actual circle/transition separation. -/
theorem d8ActualOwnModelSupport_radius_lower
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ r₀ rEnd : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (bank : Bool) (hρ : 0<ρ) (hc₁ : 0<c₁) (hSmall : 2*c₁≤C₁)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁)
    (hr₀ : 0<r₀) (hr₁ : r₀≤C₁*ρ)
    (hCut : 2*(C₁*ρ)≤rEnd) (hEnd : rEnd≤S)
    (hHit : ‖D.Z (lensRay bank r₀)-A‖=ρ)
    {w : ℂ} (hw : w∈D.Z '' modelSupport ρ c₁ C₁ r₀ rEnd bank) :
    ρ≤‖w-A‖ := by
  obtain ⟨p,hp,rfl⟩ := hw
  have hC₀ : 0<C₁ := (by positivity : 0<2*dhi).trans_le hC
  have hd : 0<C₁*ρ := mul_pos hC₀ hρ
  have hdS : C₁*ρ≤S := by linarith only [hd,hCut,hEnd]
  have hS : 0≤S := hd.le.trans hdS
  have hP := (modelSupport_connected_disk_guards bank hρ hc₁ hC₀ hSmall
    hr₀ hr₁ hCut hEnd).1 hp
  change p∈(lensRay bank '' Icc r₀ (C₁*ρ)) ∪
    (lensTransition ρ c₁ C₁ bank '' Icc (C₁*ρ) (2*(C₁*ρ))) ∪
    (lensHorizontal (c₁*ρ) bank '' Icc (2*(C₁*ρ)) rEnd) at hp
  have hBeyond (h : C₁*ρ≤‖p‖) : ρ≤‖D.Z p-A‖ := by
    have hpos : 0<(10/9:ℝ)*dhi := by positivity
    have hFar : (9/5:ℝ)*ρ≤‖p‖/((10/9:ℝ)*dhi) := by
      apply (le_div_iff₀ hpos).mpr
      calc
        _ = (2*dhi)*ρ := by ring
        _ ≤ C₁*ρ := mul_le_mul_of_nonneg_right hC hρ.le
        _ ≤ ‖p‖ := h
    have hZ := (D.distortion 0 (mem_closedBall_self hS) p hP.1).1
    rw [D.zero,sub_zero] at hZ
    have hρ' : ρ≤(9/5:ℝ)*ρ := by linarith only [hρ]
    exact hρ'.trans (hFar.trans hZ)
  rcases hp with (⟨t,ht,rfl⟩|⟨t,ht,hpt⟩)|⟨t,ht,hpt⟩
  · obtain ⟨e,_,_,_,_,_,_,hAfter,hUnique⟩ :=
      physical_lens_ray_first_exit D bank hdhi hC hρ hdS
    have he : r₀=e := hUnique r₀ ⟨hr₀.le,hr₁.trans hdS⟩ hHit
    have htS : t∈Icc 0 S := ⟨hr₀.le.trans ht.1,ht.2.trans hdS⟩
    rcases lt_or_eq_of_le ht.1 with hh|hh
    · exact (hAfter t htS (by simpa only [←he] using hh)).le
    · exact (by simpa only [←hh] using hHit : ‖D.Z (lensRay bank t)-A‖=ρ).ge
  · apply hBeyond
    rw [← hpt]
    have ht₀ : 0≤t := hd.le.trans ht.1
    change C₁*ρ ≤ ‖lensPoint t bank (lensAlpha ρ c₁ C₁ t)‖
    rw [lensPoint_norm t bank _ ht₀]
    exact ht.1
  · apply hBeyond
    have htD : C₁*ρ≤t := by linarith only [hd,ht.1]
    have hT := (lensTransition_right_value_D ρ c₁ C₁ t bank hρ hc₁ hC₀ hSmall ht.1).1
    rw [← hpt,← hT]
    change C₁*ρ ≤ ‖lensPoint t bank (lensAlpha ρ c₁ C₁ t)‖
    rw [lensPoint_norm t bank _ (hd.le.trans htD)]
    exact htD

/-- Both native stopped-lip endpoints plus the genuine height middle
avoid the open physical disk at the chosen endpoint. -/
theorem d8ActualStoppedLip_radius_lower
    {q : Scales} (E : CauchyLensEndpointAssemblyData)
    {F : ℂ→ℂ} {R dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R q.S dlo dhi K)
    {B : ℂ} {Fopp F₁ F₂ Zopp Zopp₁ : ℂ→ℂ} {σ b yL yU r₀ rOpp endOwn endOpp : ℝ}
    (DOpp : Chart q B Fopp F₁ F₂ Zopp Zopp₁ σ) {G : ℝ→ℝ}
    (ownBank oppBank : Bool)
    (hTips : 2*b≤‖E.chart.tip-B‖) (hDepth : q.V*q.S≤b)
    (hTip : E.chart.tip.im=b ∨ E.chart.tip.im= -b)
    (hMid : Icc yL yU ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀))
    (hρ₁ : E.ρ<q.my*q.t₀) (hρ₂ : E.ρ<b)
    (hdhi : 0<dhi) (hSmall : 2*q.c₁≤q.C₁) (hC : 2*dhi≤q.C₁)
    (hr₀ : 0<r₀) (hr₁ : r₀≤q.C₁*E.ρ)
    (hOwnEnd : endOwn≤q.S) (hOwnCut : 2*(q.C₁*E.ρ)≤endOwn)
    (hOpp₀ : 0<rOpp) (hOppStart : rOpp≤q.C₁*E.ρ)
    (hOppEnd : endOpp≤q.S) (hOppCut : 2*(q.C₁*E.ρ)≤endOpp)
    (hHit : ‖D.Z (lensRay ownBank r₀)-E.chart.tip‖=E.ρ)
    {z : ℂ} (hz : z∈((D.Z '' modelSupport E.ρ q.c₁ q.C₁ r₀ endOwn ownBank) ∪
      (Zopp '' modelSupport E.ρ q.c₁ q.C₁ rOpp endOpp oppBank)) ∪ graphPoint G '' Icc yL yU) :
    E.ρ≤‖z-E.chart.tip‖ := by
  rcases hz with (hF|⟨p,hp,rfl⟩)|⟨y,hy,rfl⟩
  · exact d8ActualOwnModelSupport_radius_lower D ownBank E.ρ_pos q.c₁_pos hSmall hdhi hC
      hr₀ hr₁ hOwnCut hOwnEnd hHit hF
  · have hC₀ : 0<q.C₁ := (by positivity : 0<2*dhi).trans_le hC
    have hpD := (modelSupport_connected_disk_guards oppBank E.ρ_pos q.c₁_pos hC₀ hSmall
      hOpp₀ hOppStart hOppCut hOppEnd).1 hp
    exact (actual_opposite_lip_chart_away_from_circle DOpp hTips hDepth hpD.1 hρ₂).le
  · have hy' := hMid hy
    have hI : (graphPoint G y).im=y := by simp [graphPoint,Complex.mul_im]
    rcases hTip with hU|hL
    · have H := Complex.im_le_norm (E.chart.tip-graphPoint G y)
      rw [Complex.sub_im,hU,hI,norm_sub_rev] at H
      linarith only [hy'.2,H,hρ₁]
    · have H := Complex.im_le_norm (graphPoint G y-E.chart.tip)
      rw [Complex.sub_im,hL,hI] at H
      linarith only [hy'.1,H,hρ₁]

end
end Nuttall.DeficitI
