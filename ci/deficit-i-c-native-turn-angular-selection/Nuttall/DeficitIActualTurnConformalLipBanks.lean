import Nuttall.DeficitINativeArclengthConformalLipBanks
import Nuttall.DeficitICauchyLensPhysicalTurn

/-! The actual native physical turn, using precisely the inverse
chart and arclength parent in D's turning arc. The resulting
classifier is its local polar classifier, not a substituted
global graph classifier. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open scoped Topology
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

set_option autoImplicit false

private def turnSquaredAngle (ρ c₁ C₁ : ℝ) (side : Bool) (x : ℝ) : ℝ :=
  lensTheta ρ c₁ C₁ side (Real.sqrt x)

set_option backward.isDefEq.respectTransparency false in
private theorem turnSquaredAngle_jet {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r) (side : Bool) (hr : 0<r) :
    HasDerivAt (turnSquaredAngle ρ c₁ C₁ side)
      (lensThetaD ρ c₁ C₁ side r*(1/(2*r))) (r^2) := by
  have hS : Real.sqrt (r^2)=r := Real.sqrt_sq hr.le
  have hAng : HasDerivAt (lensTheta ρ c₁ C₁ side)
      (lensThetaD ρ c₁ C₁ side r) (Real.sqrt (r^2)) := by
    rw [hS]
    exact (lensTheta_jet B side).1
  have hRoot := Real.hasDerivAt_sqrt (show r^2 ≠ 0 by positivity)
  simpa only [turnSquaredAngle,Function.comp_def,hS] using hAng.comp (r^2) hRoot

set_option maxHeartbeats 800000 in
/-- The actual native turn admits the exact signed polar bank
labels. The derivative hypothesis is actual forward chart
regularity, not a new inverse, chart direction, or branch. -/
theorem PhysicalEndpointInverseCertificate.actual_lensTurn_native_banks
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
    let Θ := turnSquaredAngle ρ c₁ C₁ side
    let ω := Complex.exp (-(((Θ ((rad s)^2):ℝ):ℂ)*Complex.I))
    let ε : ℝ := if tipUpper then -1 else 1
    let gap (τ t : ℝ) := rotatedPolarLipGap Θ (rad s)
      (ω*L (openedLipPhysicalNormal (W s) (V s) (ε*τ) t-A))
    s∈Icc 0 (cauchyCurveArclength vv (C₁*ρ) (2*(C₁*ρ))) →
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap 1 t)=
      (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap (-1) t)=
      (if right then none else some true)) := by
  intro side vv lo rad W V Θ ω ε gap hs
  let E := D.regular_lensTurn side hρ hc hC hSmall hdlo hdhi hCap
  have hRad : rad s∈Icc (C₁*ρ) (2*(C₁*ρ)) := E.inverse_mem hs
  have hR0 : 0<rad s := (mul_pos hC hρ).trans_le hRad.1
  let F (z : ℂ) := L (z-A)
  have hChart {x : ℝ} (hx : x∈Ioo lo S) :
      lensTransition ρ c₁ C₁ side x ∈ closedBall (0:ℂ) S := by
    have hx0 : 0<x := (div_pos (mul_pos hC hρ) (by norm_num : (0:ℝ)<2)).trans hx.1
    have hxN : ‖lensTransition ρ c₁ C₁ side x‖=x := lensPoint_norm x side _ hx0.le
    rw [mem_closedBall,dist_zero_right,hxN]
    exact hx.2.le
  have hWin := (D.right _ (hChart (E.compact_subset hRad))).1
  have hAt : HasDerivAt F
      (deriv L (W s-A)) (W s) := by
    have hp : W s-A∈ball (0:ℂ) R := by
      change dist (W s-A) 0<R
      rw [dist_zero_right, ← dist_eq_norm]
      exact hWin
    have ht := (hF _ hp).differentiableAt.hasDerivAt.comp (W s)
      ((hasDerivAt_id' (W s)).sub_const A)
    simpa only [F,Function.comp_def,mul_one,one_mul] using ht
  have hAngle : HasDerivAt Θ
      (lensThetaD ρ c₁ C₁ side (rad s)*(1/(2*rad s))) ((rad s)^2) :=
    turnSquaredAngle_jet ⟨hρ,hc,hC,hSmall,hRad.1,hRad.2⟩ side hR0
  have hModel (x : ℝ) (hx : x∈Ioo lo S) :
      F (D.Z (lensTransition ρ c₁ C₁ side x))=
        (x:ℂ)*Complex.exp (((Θ (x^2):ℝ):ℂ)*Complex.I) := by
    have hx0 : 0<x := (div_pos (mul_pos hC hρ) (by norm_num : (0:ℝ)<2)).trans hx.1
    change L (D.Z (lensTransition ρ c₁ C₁ side x)-A)=_
    rw [(D.right _ (hChart hx)).2]
    simp [Θ,turnSquaredAngle,Real.sqrt_sq hx0.le,lensTransition,lensPoint,
      lensTheta,lensAlpha,Complex.exp_ofReal_mul_I]
  exact E.conformal_opened_endpointLip_banks tipUpper right hs hAt hAngle hR0 hModel

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_lensTurn_native_banks
