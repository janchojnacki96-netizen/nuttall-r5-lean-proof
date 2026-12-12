import Nuttall.DeficitIPhysicalUpperVerticalGaugePhase
import Nuttall.DeficitIMellinPhysicalWeightIdentity
import Nuttall.DeficitIPhysicalUpperVerticalPhaseTrace

/-! The literal scaled D1 weight and the true upper proportional phase
give exactly the outgoing jump coefficient, not only its modulus.
The same θ and q set ε and d; the vertical coordinate t is independent.
No trace of the Cauchy row or its complementary integral is assumed. -/
namespace Nuttall.DeficitI

open Complex Filter Set
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LocalGDerivative
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open scoped Topology
noncomputable section

theorem upperVertical_scaledMellin_gauge_coefficient
    {q : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (ht : 0 ≤ t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let w := exteriorPhaseRayPoint a b 1 t
    let T := exteriorPhaseRoot a b 1 w
    let G := localG u h R lam eps w (rootSheet a u w T)
    let ell := upperVerticalGConstant a u h R lam eps
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 ≤ d*w.re →
    scaledMellinWeight q τ d w * Complex.exp (2*(q:ℂ)*(G-ell/2)) =
      Complex.exp (weightLog d w)*
        Complex.exp ((q:ℂ)*exteriorPhysicalPhase a b u h R lam eps 1 w) := by
  intro X eps d w T G ell hR hClear
  have hM : scaledMellinWeight q τ d w =
      Complex.exp (weightLog d w-(q:ℂ)*physicalMellinPotential eps w) :=
    scaledMellinWeight_eq_physical_exp hq τ hX hClear
  have hG :
      Complex.exp (-(q:ℂ)*physicalMellinPotential eps w) *
        Complex.exp (2*(q:ℂ)*(G-ell/2)) =
        Complex.exp ((q:ℂ)*exteriorPhysicalPhase a b u h R lam eps 1 w) := by
    have hqCast : ((q:ℝ):ℂ) = (q:ℂ) := by norm_cast
    simpa only [physicalMellinPotential,upperVerticalPotential,hqCast] using
      (upperVertical_actual_gauge_phase (a:=a) (b:=b) (u:=u) (h:=h)
        (R:=R) (lam:=lam) (eps:=eps) (C:=9/4-2*Real.log 2) (t:=t) (Q:=(q:ℝ))
        hu hh hb ht ha hb₂ hR)
  rw [hM,sub_eq_add_neg,Complex.exp_add,← neg_mul,mul_assoc,hG]

theorem upperVertical_scaledMellin_curved_gauge_coefficient
    {q : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let w := cartPoint a (b+t)
    let T := curvedRoot a b χ w
    let G := localG u h R lam eps w (rootSheet a u w T)
    let ell := upperVerticalGConstant a u h R lam eps
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 ≤ d*w.re →
    scaledMellinWeight q τ d w * Complex.exp (2*(q:ℂ)*(G-ell/2)) =
      Complex.exp (weightLog d w)*
        Complex.exp ((q:ℂ)*phaseWithRoot a u h R lam eps w T) := by
  intro X eps d w T G ell hR hClear
  have hPoint : exteriorPhaseRayPoint a b 1 t = w := by
    apply Complex.ext <;> simp [exteriorPhaseRayPoint,w,Complex.mul_im,Complex.mul_re]
  have hSame : curvedRoot a b χ w = exteriorPhaseRoot a b 1 w := by
    have hEv := (physical_upper_vertical_phase_common_nhds (a:=a) (b:=b) (u:=u)
      (h:=h) (R:=R) (lam:=lam) (ε:=eps) (t:=t) hb hu ht hχ hendL hendR hRight).1
    have hmem : w ∈ {z : ℂ | curvedRoot a b χ z = exteriorPhaseRoot a b 1 z} :=
      mem_of_mem_nhds (s := {z : ℂ | curvedRoot a b χ z = exteriorPhaseRoot a b 1 z}) hEv
    exact hmem
  have hGap : 128 ≤ d*(exteriorPhaseRayPoint a b 1 t).re := by rw [hPoint]; exact hClear
  have H := upperVertical_scaledMellin_gauge_coefficient hq τ hX
    (R:=R) (lam:=lam) hu hh hb ht.le ha hb₂ hR hGap
  rw [hPoint] at H
  change scaledMellinWeight q τ d w *
      Complex.exp (2*(q:ℂ)*(localG u h R lam eps w (rootSheet a u w (curvedRoot a b χ w))-ell/2)) =
    Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*phaseWithRoot a u h R lam eps w (curvedRoot a b χ w))
  rw [hSame]
  exact H

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.upperVertical_scaledMellin_gauge_coefficient
#print axioms Nuttall.DeficitI.upperVertical_scaledMellin_curved_gauge_coefficient
