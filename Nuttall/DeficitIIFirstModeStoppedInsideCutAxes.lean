import Nuttall.DeficitIIFirstModeNegativeAxisHeightMargin
import Nuttall.DeficitICauchyLensEndpointAssembly

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LensPhysicalOrientation
noncomputable section

/-- Preserve the actual inverse certificate when transporting the
clipped negative-axis identity to the stopped chart center. -/
theorem firstMode_stopped_inside_cut_axis_of_same_chart
    (Q : Scales) (tip : Bool) {A : ℂ} {a b ρ : ℝ} {χ : ℝ → ℝ}
    {L F F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (hA : A = cartPoint a (if tip then b else -b))
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hρ : 0 < ρ) (hMargin : ρ < Q.my*Q.S)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁) (hCut : Q.C₁*ρ ≤ Q.S)
    (hK : ∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ) :
    curvedCut b χ ∩ ball A ρ = d8InternalAiryUnitAxis D (-1) Q.C₁ ρ ∩ ball A ρ := by
  subst A
  exact firstMode_inside_cut_eq_negative_axis_of_height_margin Q tip D C hρ hMargin hdhi hC hCut hK

/-- Both stopped disks use the same physical pair of inverse charts
as the signed analytic atlas, including its original endpoint radii. -/
theorem firstMode_stopped_inside_cut_axes_of_signed_charts
    (Q : Scales) (E : Bool → CauchyLensEndpointAssemblyData)
    {a b : ℝ} {χ : ℝ → ℝ} {L F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
      (E tip).chart.tip (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip : Bool, Chart Q (E tip).chart.tip
      (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hTip : ∀ tip : Bool, (E tip).chart.tip = cartPoint a (if tip then b else -b))
    (hInverse : ∀ tip : Bool, (E tip).chart.Z = (D tip).Z)
    (hρ : ∀ tip : Bool, (E tip).ρ ∈ Ioc 0 Q.ρmax)
    (hMargin : ∀ tip : Bool, (E tip).ρ < Q.my*Q.S)
    (hdhi : ∀ tip : Bool, 0 < dhi tip) (hC : ∀ tip : Bool, 2*dhi tip ≤ Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t ∈ Icc 0 Q.S →
      (E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ) :
    ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) Q.C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ := by
  intro tip
  have ht := Q.transition_radius (hρ tip)
  have hc : Q.lower ≤ Q.S := by
    unfold Scales.lower
    linarith only [Q.t₀_pos,Q.t₀_lt_t₁,Q.t₁_lt_S]
  have hRadius : Q.C₁*(E tip).ρ ≤ Q.S := by
    have H := ht.trans hc
    have hp := mul_nonneg Q.C₁_nonneg (hρ tip).1.le
    linarith only [H,hp]
  have hK : ∀ t ∈ Icc 0 Q.S, (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ := by
    intro t ht
    rw [← hInverse tip]
    exact hAxis tip t ht
  have hSign : sideSign tip = (if tip then (1:ℝ) else -1) := by cases tip <;> rfl
  exact firstMode_stopped_inside_cut_axis_of_same_chart Q tip (hTip tip) (D tip)
    (by simpa only [hSign] using C tip) (hρ tip).1 (hMargin tip)
    (hdhi tip) (hC tip) hRadius hK

end
end Nuttall.DeficitII
