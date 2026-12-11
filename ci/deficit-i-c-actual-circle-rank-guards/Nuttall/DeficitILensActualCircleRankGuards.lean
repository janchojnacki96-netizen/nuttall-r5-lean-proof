import Nuttall.DeficitILensActualCircleChartGuards

/-! One genuine eventual cutoff for the same fixed C chart scales,
including the doubled actual vertical ray. -/
namespace Nuttall.DeficitI

open Set Filter
open Nuttall.DeficitI.LensCommonCollar
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The C full-phase anchor, true varying D7 wedge, and D7 signed
reference rate can use the same literal logarithmic rank radius.
The chart scales are fixed before n; there is no new choice of
a Mellin witness or a physical branch. -/
theorem eventually_log_radius_true_wedge_guards (Q : Scales) :
    ∀ᶠ n : ℕ in atTop,
      let ρ := 1/(Real.log (n:ℝ))^2
      ρ∈Ioc 0 Q.ρmax ∧ 2*ρ<Q.R ∧ Q.U*(2*ρ)≤Q.S ∧
        Q.K*(2*ρ)≤Q.V⁻¹/8 ∧ 2*ρ≤1 := by
  have ht₁ : 0<Q.t₁ := Q.t₀_pos.trans Q.t₀_lt_t₁
  have hR : 0<Q.R := (mul_pos Q.V_pos ht₁).trans Q.physical_clearance
  have hS : 0<Q.S := ht₁.trans Q.t₁_lt_S
  let rK := (Q.V⁻¹/8)/(2*(Q.K+1))
  have hrK : 0<rK := by dsimp [rK]; positivity [Q.V_pos,Q.K_nonneg]
  have hmax := eventually_log_radius_lt_chart_radius Q.ρmax_pos
  have hRad := eventually_log_radius_lt_chart_radius (show 0<Q.R/2 from div_pos hR (by norm_num))
  have hImg := eventually_log_radius_lt_chart_radius
    (show 0<Q.S/(2*Q.U) from div_pos hS (mul_pos (by norm_num) Q.U_pos))
  have hK := eventually_log_radius_lt_chart_radius hrK
  have hOne := eventually_log_radius_lt_chart_radius (show 0<(1/2:ℝ) by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℕ),hmax,hRad,hImg,hK,hOne]
    with n hn hnMax hnR hnS hnK hnOne
  let ρ := 1/(Real.log (n:ℝ))^2
  have hnR' : (1:ℝ)<n := by exact_mod_cast hn
  have hp : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hnR'))
  have h1 : 2*ρ<Q.R := by
    have H : ρ<Q.R/2 := hnR
    linarith only [H]
  have h2 : Q.U*(2*ρ)≤Q.S := by
    have H := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Q.U_pos)).1 hnS
    nlinarith only [H]
  have h3 : Q.K*(2*ρ)≤Q.V⁻¹/8 := by
    have hDen : 0<2*(Q.K+1) := by positivity [Q.K_nonneg]
    have H : ρ*(2*(Q.K+1))<Q.V⁻¹/8 := (lt_div_iff₀ hDen).1 hnK
    calc
      _ ≤ (Q.K+1)*(2*ρ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ρ*(2*(Q.K+1)) := by ring
      _ ≤ _ := H.le
  have h4 : 2*ρ≤1 := by
    have H : ρ<1/2 := hnOne
    linarith only [H]
  exact ⟨⟨hp,hnMax.le⟩,h1,h2,h3,h4⟩

end

#print axioms Nuttall.DeficitI.eventually_log_radius_true_wedge_guards

end Nuttall.DeficitI
