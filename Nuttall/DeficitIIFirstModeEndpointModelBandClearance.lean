import Nuttall.DeficitIIFirstModeEndpointModelTransverseBudget

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensActualEndpointSupport
noncomputable section

/-- A radius budget independent of the chosen stop within the actual
common radial band. No bound on (V rEnd) is imposed. -/
theorem firstMode_endpoint_transverse_radius_pos (Q : Scales) :
    0 < min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1))) := by
  refine lt_min Q.ρmax_pos (div_pos ?_ ?_)
  · exact mul_pos Q.my_pos (sub_pos.mpr Q.t₁_lt_S)
  · positivity [Q.V_pos,Q.C₁_nonneg]

/-- At the same negative-axis chart, a stop in the common radial band
gives the model-clearance input for B213. The small parameter does
not shrink the longitudinal stop interval. -/
theorem firstMode_endpoint_model_disjoint_at_band_stop
    (Q : Scales) (tip upper : Bool) {a b ρ rExit rEnd : ℝ} {χ : ℝ → ℝ}
    {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (C : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ Z Z₁
      (if tip then 1 else -1))
    (hK : ∀ t ∈ Icc 0 Q.S, Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hρ : ρ ∈ Ioc 0 (min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1)))))
    (hsmall : 2*Q.c₁ ≤ Q.C₁) (hExit₀ : 0 < rExit)
    (hExit : rExit ≤ Q.C₁*ρ) (hEnd : rEnd ∈ Icc Q.lower Q.upper) :
    Disjoint (Z '' modelSupport ρ Q.c₁ Q.C₁ rExit rEnd upper) (curvedCut b χ) := by
  have hb : ρ ∈ Ioc 0 Q.ρmax := ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have hDen : 0 < 8*Q.V*(Q.C₁+1) := by positivity [Q.V_pos,Q.C₁_nonneg]
  have h6 := (le_div_iff₀ hDen).mp (hρ.2.trans (min_le_right _ _))
  have hP : 0 < Q.my*(Q.S-Q.t₁) := mul_pos Q.my_pos (sub_pos.mpr Q.t₁_lt_S)
  have hV : 0 ≤ Q.V*ρ := mul_nonneg Q.V_pos.le hρ.1.le
  have hR : Q.upper < Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hHalf : (Q.S-Q.t₁)/2 ≤ Q.S-rEnd := by
    have H := hEnd.2
    unfold Scales.upper at H
    linarith only [H]
  have hWidth : Q.V*(2*(Q.C₁*ρ)) < Q.my*((Q.S-Q.t₁)/2) := by
    nlinarith only [h6,hP,hV]
  exact firstMode_endpoint_model_disjoint_of_transverse_budget Q tip upper C hK hρ.1
    hsmall hExit₀ hExit ((Q.transition_radius hb).trans hEnd.1) (hEnd.2.trans hR.le)
    (hWidth.trans_le (mul_le_mul_of_nonneg_left hHalf Q.my_pos.le))

end
end Nuttall.DeficitII
