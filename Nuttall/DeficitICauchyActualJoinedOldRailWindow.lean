import Nuttall.DeficitICauchyJoinedEndpointAxisStrip
import Nuttall.DeficitICauchyActualOldHorizontalBankJets

/-! Specialize the shared common-strip admission to the two already
verified literal inverse-height graphs of the *same* endpoint chart.
No overlap is inferred for separately chosen inverse graphs. -/

noncomputable section

namespace Nuttall.DeficitI.LensCommonCollar

open Complex Set Filter
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

set_option autoImplicit false

theorem Chart.actual_old_horizontal_rails_on_axis
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) {χ : ℝ→ℝ}
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ y : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (hy : y∈axisHeights q Z) (right : Bool) :
    graphPoint (d8ActualOldHorizontalBank q Z tip right ρ) y∈
      horizontalImage q Z tip right ρ := by
  obtain ⟨t,ht,rfl⟩ := hy
  exact (d8ActualOldHorizontalBank_graphJet D hχ hρ ht right).1

/-- There is a genuine open height neighbourhood simultaneously
occupied by both actual old inverse-chart banks. -/
theorem Chart.actual_old_rails_share_open_axis_window
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) {χ : ℝ→ℝ}
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) :
    ∃ lo∈interior (axisHeights q Z), ∀ᶠ y in 𝓝 lo,
      y∈axisHeights q Z ∧
      ∀ right : Bool, graphPoint (d8ActualOldHorizontalBank q Z tip right ρ) y∈
        horizontalImage q Z tip right ρ := by
  obtain ⟨lo,hlo⟩ := D.axis_strip_has_interior
  have hY : axisHeights q Z ∈ 𝓝 lo := mem_interior_iff_mem_nhds.mp hlo
  refine ⟨lo, hlo, ?_⟩
  filter_upwards [hY] with y hy
  exact ⟨hy, D.actual_old_horizontal_rails_on_axis hχ hρ hy⟩

set_option maxHeartbeats 1000000 in
/-- At a literal old join in that chart's interior, both joined
rails have the canonical signed levels in the same neighbourhood.
The strict chart inequalities hold for all offsets between them. -/
theorem Chart.actual_joined_old_rails_eventually_admit_axis_strip
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) (χ : ℝ→ℝ)
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ lo hi mid width : ℝ} (hρ : ρ∈Ioc 0 q.ρmax)
    (hWidth : 0 < width) (hLo : lo < mid) (hHi : mid + width < hi)
    (hInt : lo∈interior (axisHeights q Z)) :
    let xLeft := d8ActualOldHorizontalBank q Z tip false ρ
    let xRight := d8ActualOldHorizontalBank q Z tip true ρ
    ∀ᶠ y in 𝓝 lo, y∈axisHeights q Z ∧
      ∃ a b : ℝ, a∈Icc (-q.η) q.η ∧ b∈Icc (-q.η) q.η ∧ a<0 ∧ 0<b ∧
        joinedPhysical lo hi mid width ρ false χ xLeft y=χ y+a ∧
        joinedPhysical lo hi mid width ρ true χ xRight y=χ y+b ∧
        signedHeight F χ (-sideSign tip) y a= -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign tip) y b=q.c₁*ρ ∧
        ∀ e∈Icc a b,
          (F (shiftedPoint χ y e)).re<0 ∧
          2*(q.C₁*ρ)<‖F (shiftedPoint χ y e)‖ := by
  intro xLeft xRight
  have hY : axisHeights q Z ∈ 𝓝 lo := mem_interior_iff_mem_nhds.mp hInt
  refine D.joined_rails_eventually_admit_axis_strip χ xLeft xRight hχ hρ hWidth hLo hHi hInt ?_ ?_
  · filter_upwards [hY] with y hy
    exact D.actual_old_horizontal_rails_on_axis hχ hρ hy false
  · filter_upwards [hY] with y hy
    exact D.actual_old_horizontal_rails_on_axis hχ hρ hy true

end Nuttall.DeficitI.LensCommonCollar
