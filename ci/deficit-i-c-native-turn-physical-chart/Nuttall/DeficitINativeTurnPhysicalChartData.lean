import Nuttall.DeficitICauchyLensPhysicalTurn
import Nuttall.DeficitILensPhysicalOrientation

/-! A named, reducibly literal view of the same physical native
turn.  Chart and angle jets are checked separately rather than
elaborated inside the two-bank filtered conclusion. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section
set_option autoImplicit false

structure NativeLensTurnFrame where
  Z : ℂ→ℂ
  Z₁ : ℂ→ℂ
  ρ : ℝ
  c₁ : ℝ
  C₁ : ℝ
  S : ℝ
  side : Bool

namespace NativeLensTurnFrame

variable (T : NativeLensTurnFrame)

def start : ℝ := T.C₁*T.ρ
def lo : ℝ := T.start/2
def model : ℝ→ℂ := lensTransition T.ρ T.c₁ T.C₁ T.side
def rawPoint (x : ℝ) : ℂ := T.Z (T.model x)
def rawVelocity : ℝ→ℂ := d8PhysicalLensTurnD T.Z₁ T.ρ T.c₁ T.C₁ T.side
def rawAcceleration (Z₂ : ℂ→ℂ) : ℝ→ℂ :=
  d8PhysicalLensTurnDD T.Z₁ Z₂ T.ρ T.c₁ T.C₁ T.side
def len : ℝ := cauchyCurveArclength T.rawVelocity T.start (2*T.start)
def rad : ℝ→ℝ := cauchyCurveArclengthInv T.rawVelocity T.start T.lo T.S
def point : ℝ→ℂ := cauchyCurveArclengthParam T.rawPoint T.rawVelocity T.start T.lo T.S
def tangent : ℝ→ℂ := cauchyCurveArclengthTangent T.rawVelocity T.start T.lo T.S
def angle (x : ℝ) : ℝ := lensTheta T.ρ T.c₁ T.C₁ T.side (Real.sqrt x)

theorem point_eq_raw (s : ℝ) : T.point s=T.rawPoint (T.rad s) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem angle_jet {x : ℝ}
    (B : LensTransitionRange T.ρ T.c₁ T.C₁ x) (hx : 0<x) :
    HasDerivAt T.angle (lensThetaD T.ρ T.c₁ T.C₁ T.side x*(1/(2*x))) (x^2) := by
  have hs : Real.sqrt (x^2)=x := Real.sqrt_sq hx.le
  have hAng : HasDerivAt (lensTheta T.ρ T.c₁ T.C₁ T.side)
      (lensThetaD T.ρ T.c₁ T.C₁ T.side x) (Real.sqrt (x^2)) := by
    rw [hs]
    exact (lensTheta_jet B T.side).1
  have hs' : HasDerivAt Real.sqrt (1/(2*x)) (x^2) := by
    have H := Real.hasDerivAt_sqrt (show x^2 ≠ 0 by positivity)
    rw [hs] at H
    exact H
  have H := hAng.comp (x^2) hs'
  change HasDerivAt T.angle (lensThetaD T.ρ T.c₁ T.C₁ T.side x*(1/(2*x))) (x^2) at H
  exact H

theorem model_eq_rotated {x : ℝ} (hx : 0≤x) :
    T.model x=(x:ℂ)*Complex.exp (((T.angle (x^2):ℝ):ℂ)*Complex.I) := by
  simp [model,angle,Real.sqrt_sq hx,lensTransition,lensPoint,
    lensTheta,lensAlpha,Complex.exp_ofReal_mul_I]

end NativeLensTurnFrame

def PhysicalEndpointInverseCertificate.nativeTurnFrame
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (ρ c₁ C₁ : ℝ) (tipUpper right : Bool) : NativeLensTurnFrame :=
  ⟨D.Z,D.Z₁,ρ,c₁,C₁,S,endpointLensUpper tipUpper right⟩

set_option backward.isDefEq.respectTransparency false in
theorem PhysicalEndpointInverseCertificate.nativeTurnFrame_regular
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (tipUpper right : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(C₁*ρ)<S) :
    let T := D.nativeTurnFrame ρ c₁ C₁ tipUpper right
    CauchyRegularCurveData T.rawPoint T.rawVelocity (T.rawAcceleration D.Z₂)
      T.lo T.start (2*T.start) T.S ((7/8:ℝ)*dhi⁻¹)
      (d8LensTurnAccelCap dlo K ρ C₁) (d8LensTurnSpeedCap dlo) := by
  intro T
  exact D.regular_lensTurn (endpointLensUpper tipUpper right)
    hρ hc hC hSmall hdlo hdhi hCap

/-- Away from the endpoints of the chart parameter interval,
the same literal chart maps its native turning parent point
back to its model coordinate. -/
theorem PhysicalEndpointInverseCertificate.nativeTurnFrame_forward
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ x : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (tipUpper right : Bool) (hρ : 0<ρ) (hC : 0<C₁) :
    let T := D.nativeTurnFrame ρ c₁ C₁ tipUpper right
    x∈Ioo T.lo T.S → T.rawPoint x∈ball A R ∧ L (T.rawPoint x-A)=T.model x := by
  intro T hx
  have hx0 : 0<x := (div_pos (mul_pos hC hρ) (by norm_num : (0:ℝ)<2)).trans hx.1
  have hN : ‖T.model x‖=x := lensPoint_norm x T.side _ hx0.le
  have hMem : T.model x∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right,hN]
    exact hx.2.le
  exact D.right (T.model x) hMem

/-- The physical forward chart derivative, at a canonically
identified parent point; no new Jacobian assumption. -/
theorem nativeTurn_forward_deriv_of_image {A w : ℂ} {L : ℂ→ℂ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) (hw : w∈ball A R) :
    HasDerivAt (fun z : ℂ => L (z-A)) (deriv L (w-A)) w := by
  have hp : w-A∈ball (0:ℂ) R := by
    change dist (w-A) 0<R
    rw [dist_zero_right,← dist_eq_norm]
    exact hw
  have H := (hF _ hp).differentiableAt.hasDerivAt.comp w ((hasDerivAt_id' w).sub_const A)
  simpa only [Function.comp_def,mul_one,one_mul] using H

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.NativeLensTurnFrame.angle_jet
#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.nativeTurnFrame_regular
#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.nativeTurnFrame_forward
#print axioms Nuttall.DeficitI.nativeTurn_forward_deriv_of_image
