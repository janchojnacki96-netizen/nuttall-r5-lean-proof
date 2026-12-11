import Nuttall.DeficitIActualTurnConformalLipBanks
import Nuttall.DeficitILensTransitionArgAnchor

/-! Final ordinary angular selection on the true native turn,
using the original actual inverse certificate and the same
normal. No L² or global contour representation is used. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 950000 in
/-- On both directed normal sides of the same actual native
turn point, the literal two-lip chart region selects the
physical upward plus/minus banks. -/
theorem PhysicalEndpointInverseCertificate.actual_lensTurn_angular_banks
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (tipUpper right : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(C₁*ρ)<S)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    let side := endpointLensUpper tipUpper right
    let vv := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let lo := (C₁*ρ)/2
    let rad := cauchyCurveArclengthInv vv (C₁*ρ) lo S
    let W := cauchyCurveArclengthParam
      (fun r => D.Z (lensTransition ρ c₁ C₁ side r)) vv (C₁*ρ) lo S
    let V := cauchyCurveArclengthTangent vv (C₁*ρ) lo S
    let angle := lensTurnAngleAtSq ρ c₁ C₁
    let ε : ℝ := if tipUpper then -1 else 1
    let Z (τ t : ℝ) := L (openedLipPhysicalNormal (W s) (V s) (ε*τ) t-A)
    s∈Icc 0 (cauchyCurveArclength vv (C₁*ρ) (2*(C₁*ρ))) →
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tipUpper angle (Z 1 t)=
      (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tipUpper angle (Z (-1) t)=
      (if right then none else some true)) := by
  intro side vv lo rad W V angle ε Z hs
  let E := D.regular_lensTurn side hρ hc hC hSmall hdlo hdhi hCap
  have hr : rad s∈Icc (C₁*ρ) (2*(C₁*ρ)) := E.inverse_mem hs
  have hR0 : 0<rad s := (mul_pos hC hρ).trans_le hr.1
  let z₀ := lensTransition ρ c₁ C₁ side (rad s)
  have hnorm : ‖z₀‖=rad s := lensPoint_norm (rad s) side _ hR0.le
  have hz₀ : z₀∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right,hnorm]
    exact hr.2.trans hCap.le
  obtain ⟨hWin,hBase⟩ := D.right _ hz₀
  change W s∈ball A R at hWin
  change L (W s-A)=z₀ at hBase
  have hp : W s-A∈ball (0:ℂ) R := by
    change dist (W s-A) 0<R
    rw [dist_zero_right,← dist_eq_norm]
    exact hWin
  let Θ := endpointSignedLipAngle tipUpper right angle
  obtain ⟨hCut,hAngle,hPos,hArg⟩ :=
    actual_lensTransition_arg_anchor
      (show LensTransitionRange ρ c₁ C₁ (rad s) from ⟨hρ,hc,hC,hSmall,hr.1,hr.2⟩)
      tipUpper right
  have hEq := endpointTwoLipAngularRegion_eventually_eq_gap
    tipUpper right angle (rad s) z₀ hCut hAngle hPos hArg
  have hLimit (τ : ℝ) : Tendsto (Z τ) (𝓝[>] (0:ℝ)) (𝓝 z₀) := by
    have hA : Tendsto (fun t : ℝ => openedLipPhysicalNormal (W s) (V s) (ε*τ) t-A)
        (𝓝[>] (0:ℝ)) (𝓝 (W s-A)) :=
      (continuous_id.sub continuous_const).continuousAt.tendsto.comp
        (openedLipPhysicalNormal_tendsto (W s) (V s) (ε*τ))
    have H := (hF _ hp).continuousAt.tendsto.comp hA
    simpa only [Z,hBase] using H
  have hNormal := D.actual_lensTurn_native_banks tipUpper right
    hρ hc hC hSmall hdlo hdhi hCap hF hs
  let ω₀ := Complex.exp (-(((Θ ((rad s)^2):ℝ):ℂ)*Complex.I))
  let ω := Complex.exp (((-Θ ((rad s)^2):ℝ):ℂ)*Complex.I)
  have hω : ω₀=ω := by rw [show ω=Complex.exp (((-Θ ((rad s)^2):ℝ):ℂ)*Complex.I) from rfl,
      Complex.ofReal_neg,neg_mul] <;> rfl
  have hN : (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
        (rotatedPolarLipGap Θ (rad s) (ω₀*Z 1 t))=(if right then some false else none)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
        (rotatedPolarLipGap Θ (rad s) (ω₀*Z (-1) t))=(if right then none else some true)) := hNormal
  rw [hω] at hN
  constructor
  · filter_upwards [(hLimit 1).eventually hEq,hN.1] with t ht hn
    exact ht.trans hn
  · filter_upwards [(hLimit (-1)).eventually hEq,hN.2] with t ht hn
    exact ht.trans hn

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_lensTurn_angular_banks
