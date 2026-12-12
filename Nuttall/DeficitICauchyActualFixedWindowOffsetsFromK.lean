import Nuttall.DeficitICauchyActualJoinedBankOffsetFromK
import Nuttall.DeficitICauchyActualConjugateUpperTame

namespace Nuttall.DeficitI
open Complex Set Filter
open LensCommonCollar LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation LensGlobalBlend
open scoped Interval Topology
noncomputable section

private theorem actual_fixed_lower_width_axis_mem_nhds
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {y : ℝ}
    (hy : y∈Icc ((Z (-(q.t₀:ℂ))).im+d8AxisFixedWidth q)
      ((Z (-(q.t₀:ℂ))).im+4*d8AxisFixedWidth q)) :
    axisHeights q Z∈𝓝 y := by
  let y₀ := (Z (-(q.t₀:ℂ))).im
  let y₁ := (Z (-(q.t₁:ℂ))).im
  have hW := d8AxisFixedWidth_admissible q
  have hg := d8Chart_axisWidthGuard D hW.1 hW.2
  simp only [neg_neg,one_mul] at hg
  have hy₀ : y₀<y := hg.1.trans_le hy.1
  have hy₁ : y<y₁ := hy.2.trans_lt hg.2.2.2.1
  rw [D.axisHeights_eq_uIcc,uIcc_of_le ((hy₀.trans hy₁).le)]
  exact Icc_mem_nhds hy₀ hy₁

/-- Signed positive offset from the true original K along the
literal lower fixed-width splice, using the exact same bank
abscissa consumed by D. -/
theorem d8_actual_lower_joined_fixed_window_offset_K
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ→ℝ}
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (right : Bool) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀:ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let g := joinedPhysical l r a w ρ right χ (d8ActualOldHorizontalBank q Z false right ρ)
    ∀ y∈Icc l r, min (q.c₁*ρ/q.M) ρ ≤ sideSign right*(g y-χ y) := by
  intro w y₀ l a r g y hy
  have hAxis : y∈axisHeights q Z := mem_of_mem_nhds (actual_fixed_lower_width_axis_mem_nhds D hy)
  have hOld := d8_actual_old_horizontal_signed_offset_from_K (tipUpper:=false) D hχ hρ hAxis right
  exact d8_joined_physical_signed_offset_from_K right (d8AxisFixedWidth_admissible q).1
    (fun _ => hOld)

/-- Same signed offset on the literal reflected upper fixed-width
splice, with true physical height y = minus reflected coordinate. -/
theorem d8_actual_upper_joined_fixed_window_offset_K
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ→ℝ}
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (right : Bool) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀:ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let χr := fun u => χ (-u)
    let x := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let g := fun y => joinedPhysical l r a w ρ right χr x (-y)
    ∀ y∈Icc (-r) (-l), min (q.c₁*ρ/q.M) ρ ≤ sideSign right*(g y-χ y) := by
  intro Zr w y₀ l a r χr x g y hy
  let Q := d8Chart_conjugate D
  have hY : -y∈Icc l r := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hNear : axisHeights q Zr∈𝓝 (-y) :=
    actual_fixed_lower_width_axis_mem_nhds Q hY
  have H := d8_actual_lower_joined_fixed_window_offset_K Q (d8ConjChart_axisGraph hχ)
    hρ right (-y) hY
  have hUpper := (d8Conj_upperJoined_eventuallyEq D hχ (l:=l) (r:=r) (a:=a) (w:=w)
    hρ right hNear).eq_of_nhds
  rw [hUpper] at H
  simpa only [χr,g,neg_neg] using H

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_lower_joined_fixed_window_offset_K
#print axioms Nuttall.DeficitI.d8_actual_upper_joined_fixed_window_offset_K
