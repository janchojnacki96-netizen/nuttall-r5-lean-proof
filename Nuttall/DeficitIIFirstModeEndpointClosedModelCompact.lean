import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensCommonCollar

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI LensCommonCollar
open LensActualEndpointSupport LensEndpointAngles
set_option autoImplicit false

/-- All three closed parameter pieces give a compact physical endpoint
image. No finiteness of the set of regular heights is needed. -/
theorem firstMode_endpoint_closed_model_image_compact
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ) (side : Bool)
    {ρ rExit rEnd : ℝ} (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hExit₀ : 0 < rExit) (hExit : rExit ≤ Q.C₁*ρ)
    (hEnd : 2*(Q.C₁*ρ) ≤ rEnd) (hDisk : rEnd ≤ Q.S) :
    IsCompact (Z '' modelSupport ρ Q.c₁ Q.C₁ rExit rEnd side) := by
  have hc : 0 < Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  let S := modelSupport ρ Q.c₁ Q.C₁ rExit rEnd side
  have hR : IsCompact (lensRay side '' Icc rExit (Q.C₁*ρ)) :=
    isCompact_Icc.image_of_continuousOn
      (fun r _ => (lensRay_jet side r).1.continuousAt.continuousWithinAt)
  have hT : IsCompact (lensTransition ρ Q.c₁ Q.C₁ side '' Icc (Q.C₁*ρ) (2*(Q.C₁*ρ))) :=
    isCompact_Icc.image_of_continuousOn
      (fun r hr => (lensTransition_jet ⟨hρ,Q.c₁_pos,hc,hSmall,hr.1,hr.2⟩ side).1.continuousAt.continuousWithinAt)
  have hm := mul_pos Q.c₁_pos hρ
  have hmd := mul_le_mul_of_nonneg_right hSmall hρ.le
  have hH : IsCompact (lensHorizontal (Q.c₁*ρ) side '' Icc (2*(Q.C₁*ρ)) rEnd) :=
    isCompact_Icc.image_of_continuousOn (fun r hr =>
      (lensHorizontal_jet _ r side hm.le (by nlinarith only [hm,hmd,hr.1])).1.continuousAt.continuousWithinAt)
  have hs : IsCompact S := (hR.union hT).union hH
  have hSub := (modelSupport_connected_disk_guards side hρ Q.c₁_pos hc hSmall
    hExit₀ hExit hEnd hDisk).1
  exact hs.image_of_continuousOn (fun z hz =>
    (C.inverse z (hSub hz).1).1.continuousAt.continuousWithinAt)

end Nuttall.DeficitII
