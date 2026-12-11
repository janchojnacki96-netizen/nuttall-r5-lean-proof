import Nuttall.DeficitICauchyActualStoppedLipCircleContact
import Nuttall.DeficitICauchyLensEndpointCarrier

/-! From the actual clipped lip's exact circle contact to each
native circle-cell incidence. The exit is read off the very same
physical endpoint frame and no arbitrary matching node is chosen. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

theorem d8ActualStoppedLip_each_nativeCircle_contact
    {q : Scales} (E : CauchyLensEndpointAssemblyData)
    {F : ℂ → ℂ} {R dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R q.S dlo dhi K)
    {B : ℂ} {Fopp F₁ F₂ Zopp Zopp₁ : ℂ → ℂ} {σ b yL yU rOpp endOwn endOpp : ℝ}
    (DOpp : Chart q B Fopp F₁ F₂ Zopp Zopp₁ σ) {G : ℝ → ℝ}
    (ownBank oppBank : Bool)
    (hZ : E.chart.Z = D.Z) (hCollarStop : (E.collar ownBank).stop = q.C₁*E.ρ)
    (hTips : 2*b ≤ ‖E.chart.tip-B‖) (hDepth : q.V*q.S ≤ b)
    (hTip : E.chart.tip.im = b ∨ E.chart.tip.im = -b)
    (hMid : Icc yL yU ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀))
    (hρ₁ : E.ρ < q.my*q.t₀) (hρ₂ : E.ρ < b)
    (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁) (hC : 2*dhi ≤ q.C₁)
    (hOwnEnd : endOwn ≤ q.S) (hOwnCut : 2*(q.C₁*E.ρ) ≤ endOwn)
    (hOpp₀ : 0 < rOpp) (hOppStart : rOpp ≤ q.C₁*E.ρ)
    (hOppEnd : endOpp ≤ q.S) (hOppCut : 2*(q.C₁*E.ρ) ≤ endOpp) :
    let r := (E.collar ownBank).start
    let lip := ((D.Z '' modelSupport E.ρ q.c₁ q.C₁ r endOwn ownBank) ∪
      (Zopp '' modelSupport E.ρ q.c₁ q.C₁ rOpp endOpp oppBank)) ∪
        (graphPoint G '' Icc yL yU)
    ∀ i : Fin 24, (E.analyticSource (.inl i)).closedSource ∩ lip ⊆ {D.Z (lensRay ownBank r)} := by
  intro r lip i z hz
  have hr₀ : 0 ≤ r := (E.collar ownBank).start_pos.le
  have hrd : r ≤ q.C₁*E.ρ := by
    have H := (E.collar ownBank).regular.ordered
    rwa [hCollarStop] at H
  have hd : 0 ≤ q.C₁*E.ρ := mul_nonneg q.C₁_nonneg E.ρ_pos.le
  have hrS : r ≤ q.S := hrd.trans ((by linarith only [hd] : q.C₁*E.ρ ≤ 2*(q.C₁*E.ρ)).trans
    (hOwnCut.trans hOwnEnd))
  have hHit : ‖D.Z (lensRay ownBank r)-E.chart.tip‖ = E.ρ := by
    have H := (E.collar ownBank).circle_exit
    rw [E.side ownBank] at H
    change ‖E.chart.Z (cauchyAiryLensDirection ownBank*(r:ℂ))-E.chart.tip‖ = E.ρ at H
    rw [d8AiryModelRay_eq]
    simpa only [hZ] using H
  have hContact : lip ∩ {w : ℂ | ‖w-E.chart.tip‖ = E.ρ} = {D.Z (lensRay ownBank r)} :=
    d8ActualStoppedLip_circle_eq_nativeExit E D DOpp (G := G) (rNative := r) ownBank oppBank
      hTips hDepth hTip hMid hρ₁ hρ₂ hdhi hSmall hC hOwnEnd hOwnCut
      hOpp₀ hOppStart hOppEnd hOppCut ⟨⟨hr₀,hrS⟩,hHit⟩
  have hc : z ∈ {w : ℂ | ‖w-E.chart.tip‖ = E.ρ} := by
    rw [← E.circle_closedSources]
    exact mem_iUnion_of_mem i hz.1
  rw [← hContact]
  exact ⟨hz.2,hc⟩

end Nuttall.DeficitI
