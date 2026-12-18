import Nuttall.DeficitIIFirstModeNegativeAxisHeightMargin
import Nuttall.DeficitIIFirstModeAnalyticOffSameSignedCharts
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric CurvedRoot LensCommonCollar TruncatedDeformation
open LensHorizontalOverlap
noncomputable section

/-- The tube collar guard already forces the disk below the signed
vertical height budget. No extra lower bound on my is needed. -/
theorem firstMode_height_margin_of_tiny_radius
    {Q : Scales} {A : ℂ} {Lc F F₁ F₂ : ℂ → ℂ} {dlo dhi σ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ)
    (hρ : 0 < ρ) (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀) :
    ρ < Q.my*Q.S := by
  have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hV : dhi⁻¹ ≤ Q.V :=
    D.centerSpeedLower.trans (C.inverse_speed (mem_ball_self hS))
  have hOne : 1 ≤ Q.V*dhi :=
    (div_le_iff₀ hdhi).mp (by simpa only [one_div] using hV)
  have hc : 1 ≤ Q.V*(2*Q.C₁) :=
    hOne.trans (mul_le_mul_of_nonneg_left (by linarith only [hC,hdhi]) Q.V_pos.le)
  calc
    ρ ≤ Q.V*(2*(Q.C₁*ρ)) := by
      convert mul_le_mul_of_nonneg_right hc hρ.le using 1 <;> ring
    _ < Q.my*Q.t₀ := hTiny
    _ < Q.my*Q.S := mul_lt_mul_of_pos_left (Q.t₀_lt_t₁.trans Q.t₁_lt_S) Q.my_pos

private theorem firstMode_recenter_cut_axis
    (Q : Scales) {A A' : ℂ} {Lc F F₁ F₂ : ℂ → ℂ} {dlo dhi σ ρ : ℝ}
    (hA : A = A') (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ) :
    ∃ D' : PhysicalEndpointInverseCertificate A' Lc Q.R Q.S dlo dhi Q.K,
      Chart Q A' F F₁ F₂ D'.Z D'.Z₁ σ ∧
      D'.Z = D.Z ∧ d8InternalAiryUnitAxis D' (-1) Q.C₁ ρ = d8InternalAiryUnitAxis D (-1) Q.C₁ ρ := by
  subst A'
  exact ⟨D,C,rfl,rfl⟩

set_option maxHeartbeats 3200000 in
/-- Derive the exact old-cut/negative-axis incidence and its one
circle contact for each actual signed endpoint on the same stop.
Both are consequences of the guards used for the horizontal atlas. -/
theorem firstMode_signed_cut_geometry_of_tiny_radius
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    {a b ρ : ℝ} {χ : ℝ → ℝ} {Lc F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lc tip) Q.R Q.S
      (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hTip : ∀ tip : Bool, (E tip).chart.tip = cartPoint a (if tip then b else -b))
    (hRad : ∀ tip : Bool, (E tip).ρ = ρ)
    (hρ : 0 < ρ) (hdhi : ∀ tip, 0 < dhi tip) (hC : ∀ tip, 2*dhi tip ≤ Q.C₁)
    (hCut : Q.C₁*ρ ≤ Q.S) (hTiny : Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀)
    (hK : ∀ tip t, t ∈ Icc 0 Q.S → (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ) :
    ∀ tip : Bool,
      (curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
        d8InternalAiryUnitAxis (D tip) (-1) Q.C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ) ∧
      (∃ v : ℂ, curvedCut b χ ∩ {z : ℂ | ‖z-(E tip).chart.tip‖=(E tip).ρ} = {v}) := by
  intro tip
  obtain ⟨D',C',hZ,hAxis⟩ := firstMode_recenter_cut_axis Q (ρ:=ρ) (hTip tip) (D tip) (C tip)
  have hc : Chart Q (cartPoint a (if tip then b else -b)) (F tip) (F₁ tip) (F₂ tip)
      D'.Z D'.Z₁ (if tip then 1 else -1) := by simpa only [sideSign] using C'
  have hm := firstMode_height_margin_of_tiny_radius (D tip) (C tip) hρ (hdhi tip) (hC tip) hTiny
  have hk : ∀ t ∈ Icc 0 Q.S, D'.Z (-(t:ℂ)) ∈ curvedCut b χ := by
    intro t ht
    simpa only [hZ] using hK tip t ht
  constructor
  · have e := firstMode_inside_cut_eq_negative_axis_of_height_margin Q tip D' hc hρ hm
      (hdhi tip) (hC tip) hCut hk
    simpa only [hRad,hTip,hAxis] using e
  · have e := firstMode_cut_circle_single_contact_of_height_margin Q tip D' hc hρ hm
      (hdhi tip) (hC tip) hCut hk
    simpa only [hRad,hTip] using e

end
end Nuttall.DeficitII
