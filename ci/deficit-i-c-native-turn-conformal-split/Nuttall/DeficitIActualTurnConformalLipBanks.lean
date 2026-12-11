import Nuttall.DeficitINativeArclengthConformalLipBanks
import Nuttall.DeficitINativeTurnPhysicalChartData

/-! Exact native physical turn polar labels. This file consumes
separately checked chart, angle, and regular-parent data; no
local analytic identity is rebuilt inside the filtered goal. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensEndpointAngles
open scoped Topology

noncomputable section
set_option autoImplicit false

def NativeLensTurnFrame.normalProbe (T : NativeLensTurnFrame)
    (A : ℂ) (L : ℂ→ℂ) (tipUpper : Bool) (s τ t : ℝ) : ℂ :=
  let ε : ℝ := if tipUpper then -1 else 1
  L (openedLipPhysicalNormal (T.point s) (T.tangent s) (ε*τ) t-A)

def NativeLensTurnFrame.polarProbe (T : NativeLensTurnFrame)
    (A : ℂ) (L : ℂ→ℂ) (tipUpper : Bool) (s τ t : ℝ) : ℝ :=
  let r := T.rad s
  let ω := Complex.exp (-(((T.angle (r^2):ℝ):ℂ)*Complex.I))
  rotatedPolarLipGap T.angle r (ω*T.normalProbe A L tipUpper s τ t)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual native turn admits the exact signed polar bank
labels. The forward point, its tangent and the radial jet are
the projections of one true native frame. -/
theorem PhysicalEndpointInverseCertificate.actual_lensTurn_native_banks
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (tipUpper right : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(C₁*ρ)<S)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    let T := D.nativeTurnFrame ρ c₁ C₁ tipUpper right
    s∈Icc 0 T.len →
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
      (T.polarProbe A L tipUpper s 1 t)=(if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
      (T.polarProbe A L tipUpper s (-1) t)=(if right then none else some true)) := by
  intro T hs
  let E := D.nativeTurnFrame_regular tipUpper right hρ hc hC hSmall hdlo hdhi hCap
  have hr : T.rad s∈Icc T.start (2*T.start) := E.inverse_mem hs
  have hr0 : 0<T.rad s := (mul_pos hC hρ).trans_le hr.1
  have hChart (x : ℝ) (hx : x∈Ioo T.lo T.S) :=
    D.nativeTurnFrame_forward (x:=x) tipUpper right hρ hC hx
  have hWin : T.point s∈ball A R := by
    rw [T.point_eq_raw]
    exact (hChart _ (E.compact_subset hr)).1
  have ht := nativeTurn_forward_deriv_of_image hF hWin
  have hJ := T.angle_jet
    (show LensTransitionRange T.ρ T.c₁ T.C₁ (T.rad s) from
      ⟨hρ,hc,hC,hSmall,hr.1,hr.2⟩) hr0
  have hModel (x : ℝ) (hx : x∈Ioo T.lo T.S) :
      L (T.rawPoint x-A)=(x:ℂ)*Complex.exp (((T.angle (x^2):ℝ):ℂ)*Complex.I) := by
    have h₀ : 0<x := (div_pos (mul_pos hC hρ) (by norm_num : (0:ℝ)<2)).trans hx.1
    exact (hChart x hx).2.trans (T.model_eq_rotated h₀.le)
  exact E.conformal_opened_endpointLip_banks (s:=s) (Θ:=T.angle)
    tipUpper right hs ht hJ hr0 hModel

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_lensTurn_native_banks
