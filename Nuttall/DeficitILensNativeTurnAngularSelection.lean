import Nuttall.DeficitIActualTurnConformalLipBanks
import Nuttall.DeficitILensTransitionArgAnchor

/-! The literal two-lip angle region on either normal side of
one genuine native turning point. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
theorem PhysicalEndpointInverseCertificate.actual_lensTurn_angular_banks
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (tipUpper right : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(C₁*ρ)<S)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    let T := D.nativeTurnFrame ρ c₁ C₁ tipUpper right
    let angle := lensTurnAngleAtSq ρ c₁ C₁
    s∈Icc 0 T.len →
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tipUpper angle
      (T.normalProbe A L tipUpper s 1 t)=(if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tipUpper angle
      (T.normalProbe A L tipUpper s (-1) t)=(if right then none else some true)) := by
  intro T angle hs
  let E := D.nativeTurnFrame_regular tipUpper right hρ hc hC hSmall hdlo hdhi hCap
  have hr : T.rad s∈Icc T.start (2*T.start) := E.inverse_mem hs
  let z₀ := T.model (T.rad s)
  have hWin : T.point s∈ball A R := by
    rw [T.point_eq_raw]
    exact (D.nativeTurnFrame_forward tipUpper right hρ hC (E.compact_subset hr)).1
  have hBase : L (T.point s-A)=z₀ := by
    rw [T.point_eq_raw]
    exact (D.nativeTurnFrame_forward tipUpper right hρ hC (E.compact_subset hr)).2
  obtain ⟨hCut,hAngle,hPos,hArg⟩ :=
    actual_lensTransition_arg_anchor
      (show LensTransitionRange ρ c₁ C₁ (T.rad s) from ⟨hρ,hc,hC,hSmall,hr.1,hr.2⟩)
      tipUpper right
  have hEq := endpointTwoLipAngularRegion_eventually_eq_gap
    tipUpper right angle (T.rad s) z₀ hCut hAngle hPos hArg
  have hAngleEq : endpointSignedLipAngle tipUpper right angle=T.angle := rfl
  rw [hAngleEq] at hEq
  have hω : Complex.exp (((-T.angle ((T.rad s)^2):ℝ):ℂ)*Complex.I)=
      Complex.exp (-(((T.angle ((T.rad s)^2):ℝ):ℂ)*Complex.I)) := by
    rw [Complex.ofReal_neg,neg_mul]
  have hLabel :
      (fun z => endpointTwoLipAngularRegion tipUpper angle z) =ᶠ[𝓝 z₀]
      (fun z => endpointPolarLipRegion tipUpper right
        (rotatedPolarLipGap T.angle (T.rad s)
          (Complex.exp (-(((T.angle ((T.rad s)^2):ℝ):ℂ)*Complex.I))*z))) := by
    simpa only [hω] using hEq
  let ε : ℝ := if tipUpper then -1 else 1
  have ht := nativeTurn_forward_deriv_of_image hF hWin
  have hLimit (τ : ℝ) :
      Tendsto (T.normalProbe A L tipUpper s τ) (𝓝[>] (0:ℝ)) (𝓝 z₀) := by
    have H := ht.continuousAt.tendsto.comp
      (openedLipPhysicalNormal_tendsto (T.point s) (T.tangent s) (ε*τ))
    have hFun : ((fun z : ℂ => L (z-A)) ∘
        openedLipPhysicalNormal (T.point s) (T.tangent s) (ε*τ)) =
          T.normalProbe A L tipUpper s τ := by
      funext k
      rfl
    rw [hFun,hBase] at H
    exact H
  obtain ⟨hp,hm⟩ := D.actual_lensTurn_native_banks (s:=s) tipUpper right
    hρ hc hC hSmall hdlo hdhi hCap hF hs
  constructor
  · filter_upwards [(hLimit 1).eventually hLabel,hp] with t ht hn
    exact ht.trans hn
  · filter_upwards [(hLimit (-1)).eventually hLabel,hm] with t ht hn
    exact ht.trans hn

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_lensTurn_angular_banks
