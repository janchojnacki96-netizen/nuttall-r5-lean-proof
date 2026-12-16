import Nuttall.DeficitIIFirstModeNegativeAxisHeightMargin
import Nuttall.DeficitICauchyLensEndpointAssembly

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
noncomputable section

/-- Produce the required circle singletons on the actual endpoint frames
using their own inverse maps. The common collar radius bound also yields
the chart-radius bound for the clipped negative axis. -/
theorem firstMode_stopped_circle_singletons_of_signed_axes
    (Q : Scales) (E : Bool → CauchyLensEndpointAssemblyData)
    {a b : ℝ} {χ : ℝ → ℝ} {L F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
      (cartPoint a (if tip then b else -b)) (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip : Bool, Chart Q (cartPoint a (if tip then b else -b))
      (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hTip : ∀ tip : Bool, (E tip).chart.tip = cartPoint a (if tip then b else -b))
    (hInverse : ∀ tip : Bool, (E tip).chart.Z = (D tip).Z)
    (hρ : ∀ tip : Bool, (E tip).ρ ∈ Ioc 0 Q.ρmax)
    (hMargin : ∀ tip : Bool, (E tip).ρ < Q.my*Q.S)
    (hdhi : ∀ tip : Bool, 0 < dhi tip) (hC : ∀ tip : Bool, 2*dhi tip ≤ Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t ∈ Icc 0 Q.S →
      (E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ) :
    ∀ tip : Bool, ∃ z : ℂ,
      curvedCut b χ ∩ {w : ℂ | ‖w-(E tip).chart.tip‖ = (E tip).ρ} = {z} := by
  intro tip
  have ht := Q.transition_radius (hρ tip)
  have hc : Q.lower ≤ Q.S := by
    unfold Scales.lower
    linarith only [Q.t₀_pos,Q.t₀_lt_t₁,Q.t₁_lt_S]
  have hRadius : Q.C₁*(E tip).ρ ≤ Q.S := by
    have H := ht.trans hc
    have hp := mul_nonneg Q.C₁_nonneg (hρ tip).1.le
    linarith only [H,hp]
  have hK : ∀ t∈Icc 0 Q.S, (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ := by
    intro t ht
    rw [← hInverse tip]
    exact hAxis tip t ht
  rw [hTip tip]
  exact firstMode_cut_circle_single_contact_of_height_margin Q tip (D tip) (C tip)
    (hρ tip).1 (hMargin tip) (hdhi tip) (hC tip) hRadius hK

end
end Nuttall.DeficitII
