import Nuttall.DeficitILensActualCircleRankGuards
import Nuttall.DeficitICauchyCommonAxisFixedWidth
import Nuttall.DeficitICauchyNativeEndpointShortRadius
import Nuttall.DeficitIAiryActualFirstOrderCircleBudget

/-! Use one logarithmic radius and one rank cutoff for the actual
fixed-width stopped contour and its D7/D9 scalar gates. The chart
scales and all analytic constants are fixed before this cutoff. -/

noncomputable section

namespace Nuttall.DeficitI

open Set Filter
open LensCommonCollar Airy Airy.Saddle

set_option autoImplicit false

/-- The strict upper bound on the positive logarithmic radius
is preserved when multiplied by a fixed positive coefficient. -/
private theorem eventually_stopped_log_radius_mul_lt
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, A * (1/(Real.log (n:ℝ))^2) < B := by
  filter_upwards [eventually_log_radius_lt_chart_radius (div_pos hB hA)] with n hn
  simpa only [mul_comm (1/(Real.log (n:ℝ))^2) A] using (lt_div_iff₀ hA).mp hn

/-- No chart, axis height, or actual radial stop is selected here.
The fixed radius cap may also meet independently known positive
circle, inward-chart, and central-tube caps. -/
theorem eventually_actual_firstOrder_stopped_radius_guards
    (Q : Scales) {dlo dhi rFix : ℝ} (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hc₁ : 0 < Q.c₁) (hC₁ : 2*dhi ≤ Q.C₁) (hFix : 0 < rFix) :
    ∀ᶠ n : ℕ in atTop,
      let ρ := 1/(Real.log (n:ℝ))^2
      1 < n ∧ ρ ∈ Ioc 0 Q.ρmax ∧ 2*ρ < Q.R ∧ Q.U*(2*ρ) ≤ Q.S ∧
      Q.K*(2*ρ) ≤ Q.V⁻¹/8 ∧ 2*ρ ≤ 1 ∧ ρ < rFix ∧
      ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius Q.ρmax Q.C₁ dlo dhi Q.K) ∧
      ρ < d8AxisFixedWidth Q ∧ ρ < Q.my*Q.t₀ ∧ Q.C₁*ρ < Q.S ∧
      Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀ ∧
      Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q ∧ Q.c₁*ρ ≤ (Q.t₁-Q.t₀)/2 := by
  have hCpos : 0 < Q.C₁ := (mul_pos (by norm_num : (0:ℝ)<2) hdhi).trans_le hC₁
  have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hDepth : 0 < Q.my*Q.t₀ := mul_pos Q.my_pos Q.t₀_pos
  have hWidth : 0 < d8AxisFixedWidth Q := (d8AxisFixedWidth_admissible Q).1
  have hDiff : 0 < (Q.t₁-Q.t₀)/2 := div_pos (sub_pos.mpr Q.t₀_lt_t₁) (by norm_num)
  have hKnorm : 0 ≤ Q.K/((8/9:ℝ)*dlo)^3 :=
    div_nonneg Q.K_nonneg (pow_nonneg (mul_nonneg (by norm_num) hdlo.le) 3)
  have hNative : 0 < d8NativeEndpoint_shortRadius Q.ρmax Q.C₁ dlo dhi Q.K :=
    (d8NativeEndpoint_shortRadius_admissible Q.ρmax_pos hdhi.le hCpos.le hKnorm).1
  filter_upwards [eventually_gt_atTop (1:ℕ), eventually_log_radius_true_wedge_guards Q,
    eventually_log_radius_lt_chart_radius hFix, eventually_log_radius_lt_chart_radius hNative,
    eventually_log_radius_lt_chart_radius hWidth, eventually_log_radius_lt_chart_radius hDepth,
    eventually_stopped_log_radius_mul_lt hCpos hS,
    eventually_stopped_log_radius_mul_lt (mul_pos Q.V_pos (mul_pos (by norm_num : (0:ℝ)<2) hCpos)) hDepth,
    eventually_stopped_log_radius_mul_lt (mul_pos Q.V_pos hc₁) hWidth,
    eventually_stopped_log_radius_mul_lt hc₁ hDiff]
    with n hn hWedge hρFix hρNative hρWidth hρDepth hρCut hClear hPad hWindow
  let ρ := 1/(Real.log (n:ℝ))^2
  obtain ⟨hρ,hR,hU,hK,hOne⟩ := hWedge
  refine ⟨hn,hρ,hR,hU,hK,hOne,hρFix,⟨hρ.1,hρNative.le⟩,hρWidth,hρDepth,hρCut,?_,?_,hWindow.le⟩
  · change Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀
    simpa only [mul_assoc] using hClear
  · change Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q
    simpa only [mul_assoc] using hPad.le

/-- At the same positive rank and physical Mellin argument, provide
the two numeric budgets and a strict stopped-contour radius. The
slack uses the two actual decay coefficients, not the physical
height. This neither constructs native geometry nor proves a jump. -/
theorem exists_actual_firstOrder_stopped_rank_guards
    (Q : Scales) {dlo dhi rFix κ K W G cL cV Ac BL BV Cnum Bnum : ℝ}
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hc₁ : 0 < Q.c₁) (hC₁ : 2*dhi ≤ Q.C₁)
    (hFix : 0 < rFix) (hκ : 0 < κ) (hK : 0 ≤ K) (hW : 0 ≤ W) (hG : 0 ≤ G)
    (hcL : 0 < cL) (hcV : 0 < cV) (hAc : 0 ≤ Ac) (hBL : 0 ≤ BL) (hBV : 0 ≤ BV) :
    let β := min cL (cV/2)
    0 < β ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (hn : 0 < n) (t : ℝ), 0 ≤ t → ∀ (hX : 0 < Real.pi*Real.exp (4*t)),
      let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
      let ρ := 1/(Real.log (n:ℝ))^2
      let aV := cV*ε
      (1 < n ∧ ρ ∈ Ioc 0 Q.ρmax ∧ 2*ρ < Q.R ∧ Q.U*(2*ρ) ≤ Q.S ∧
        Q.K*(2*ρ) ≤ Q.V⁻¹/8 ∧ 2*ρ ≤ 1 ∧ ρ < rFix ∧
        ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius Q.ρmax Q.C₁ dlo dhi Q.K) ∧
        ρ < d8AxisFixedWidth Q ∧ ρ < Q.my*Q.t₀ ∧ Q.C₁*ρ < Q.S ∧
        Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀ ∧
        Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q ∧ Q.c₁*ρ ≤ (Q.t₁-Q.t₀)/2) ∧
      D7CircleBudget (n:ℝ) ρ κ ε Q.V⁻¹ K W G ∧
      1 ≤ Real.log (n:ℝ) ∧ β/Real.log (n:ℝ) ≤ cL ∧ β/Real.log (n:ℝ) ≤ aV ∧
      40320 ≤ β*Real.log (n:ℝ) ∧
      87178291200*(2*Real.sqrt 2*(Cnum^2*Bnum)*d9JumpConstant Ac Ac BL BV)
        ≤ (Real.log (n:ℝ))^2 ∧
      D9ScalarBudget (n:ℝ) ρ cL aV Ac Ac BL BV (Cnum^2*Bnum) := by
  intro β
  obtain ⟨Nr,hr⟩ := eventually_atTop.1
    (eventually_actual_firstOrder_stopped_radius_guards Q hdlo hdhi hc₁ hC₁ hFix)
  obtain ⟨Nc,hc,hCircle⟩ := exists_actual_firstOrder_d7_circle_budget
    (c:=Q.V⁻¹) hκ (inv_pos.mpr Q.V_pos) hK hW hG
  obtain ⟨hβ,Nd,hd,hDecay⟩ := exists_actual_firstOrder_d9_scalar_budget
    (Ap:=Ac) (Am:=Ac) (C₀:=Cnum) (B₀:=Bnum) hcL hcV hAc hBL hBV
  let N := max Nr (max Nc Nd)
  have hNd : Nd ≤ N := (le_max_right Nc Nd).trans (le_max_right Nr _)
  have hNc : Nc ≤ N := (le_max_left Nc Nd).trans (le_max_right Nr _)
  refine ⟨hβ,N,hd.trans_le hNd,?_⟩
  intro n hnN hn t ht hX ε ρ aV
  exact ⟨hr n ((le_max_left Nr (max Nc Nd)).trans hnN),
    hCircle n (hNc.trans hnN) hn t ht hX, hDecay n (hNd.trans hnN) hn t ht hX⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.eventually_actual_firstOrder_stopped_radius_guards
#print axioms Nuttall.DeficitI.exists_actual_firstOrder_stopped_rank_guards
