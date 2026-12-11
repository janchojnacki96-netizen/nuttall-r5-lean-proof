import Nuttall.DeficitICauchyActualJoinedOldRailWindow
import Nuttall.DeficitICauchyCommonAxisFixedWidth
import Nuttall.DeficitICauchyConjugateUpperBanks

/-! At each exact fixed-window parallel stop, both literal graph banks
agree near the seam with the canonical horizontal levels of that tip.
The upper graph is first evaluated in its own low reference coordinate
and reflected back to original physical height; the charts at the two
different tips are never identified. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

set_option autoImplicit false

theorem d8Chart_lowerReference_fixedJoinInterior
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let a := y₀ + 2*w
    let r := y₀ + 4*w
    0 < w ∧ l < a ∧ a + w < r ∧ l ∈ interior (axisHeights q Z) := by
  intro w y₀ l a r
  let y₁ := (Z (-(q.t₁ : ℂ))).im
  have hW := d8AxisFixedWidth_admissible q
  have H := d8Chart_axisWidthGuard D hW.1 hW.2
  simp only [neg_neg, one_mul] at H
  have h₀ : y₀ < l := H.1
  have hla : l < a := H.2.1
  have har : a + w < r := H.2.2.1
  have hr : r < y₁ := H.2.2.2.1
  have hlr : l < r := by linarith only [hla, har, hW.1]
  have h₁ : l < y₁ := hlr.trans hr
  refine ⟨hW.1, hla, har, ?_⟩
  rw [D.axisHeights_eq_uIcc]
  change l ∈ interior (uIcc y₀ y₁)
  rw [uIcc_of_le (h₀.trans h₁).le, interior_Icc]
  exact ⟨h₀, h₁⟩

/-- Lower physical splice at the exact fixed-window stop from the
opened-lip construction, with both true old banks on one chart. -/
theorem d8ActualLower_fixedStop_admit_axisStrip
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let a := y₀ + 2*w
    let r := y₀ + 4*w
    let G := fun (right : Bool) => joinedPhysical l r a w ρ right χ
      (d8ActualOldHorizontalBank q Z false right ρ)
    ∀ᶠ y in 𝓝 l, y ∈ axisHeights q Z ∧
      ∃ d e : ℝ, d ∈ Icc (-q.η) q.η ∧ e ∈ Icc (-q.η) q.η ∧ d < 0 ∧ 0 < e ∧
        G false y = χ y + d ∧ G true y = χ y + e ∧
        signedHeight F χ (-sideSign false) y d = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign false) y e = q.c₁*ρ ∧
        ∀ b ∈ Icc d e, (F (shiftedPoint χ y b)).re < 0 ∧
          2*(q.C₁*ρ) < ‖F (shiftedPoint χ y b)‖ := by
  intro w y₀ l a r G
  have H := d8Chart_lowerReference_fixedJoinInterior D
  exact D.actual_joined_old_rails_eventually_admit_axis_strip (tip := false)
    χ hχ hρ H.1 H.2.1 H.2.2.1 H.2.2.2

private theorem d8Conj_fixedStop_shifted_chart (F : ℂ → ℂ) (χ : ℝ → ℝ) (u d : ℝ) :
    d8ConjugateChartFn F (shiftedPoint (fun v => χ (-v)) u d) =
      (starRingEnd ℂ) (F (shiftedPoint χ (-u) d)) := by
  have H := d8GraphPoint_reflectHeight χ (-u)
  rw [neg_neg] at H
  have hs : shiftedPoint (fun v => χ (-v)) u d = (starRingEnd ℂ) (shiftedPoint χ (-u) d) := by
    simp only [shiftedPoint, H, map_add, Complex.conj_ofReal]
  rw [hs]
  have hStar : (starRingEnd ℂ) ((starRingEnd ℂ) (shiftedPoint χ (-u) d)) =
      shiftedPoint χ (-u) d := star_star _
  simp only [d8ConjugateChartFn, hStar]

set_option maxHeartbeats 1200000 in
/-- Upper physical splice at its own reflected fixed-window stop.
The eventual statement is in the ordinary filter of its actual
physical height, with the original forward chart and the same
upper old-bank functions used in the stopped opened lip. -/
theorem d8ActualUpper_fixedStop_admit_axisStrip
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let a := y₀ + 2*w
    let r := y₀ + 4*w
    let χr := fun u => χ (-u)
    let x := fun (right : Bool) u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let G := fun (right : Bool) y => joinedPhysical l r a w ρ right χr (x right) (-y)
    ∀ᶠ y in 𝓝 (-l), y ∈ axisHeights q Z ∧
      ∃ d e : ℝ, d ∈ Icc (-q.η) q.η ∧ e ∈ Icc (-q.η) q.η ∧ d < 0 ∧ 0 < e ∧
        G false y = χ y + d ∧ G true y = χ y + e ∧
        signedHeight F χ (-sideSign true) y d = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign true) y e = q.c₁*ρ ∧
        ∀ b ∈ Icc d e, (F (shiftedPoint χ y b)).re < 0 ∧
          2*(q.C₁*ρ) < ‖F (shiftedPoint χ y b)‖ := by
  intro Zr w y₀ l a r χr x G
  let Q := d8Chart_conjugate D
  have hInt : l ∈ interior (axisHeights q Zr) :=
    (d8Chart_lowerReference_fixedJoinInterior Q).2.2.2
  have hAxis : axisHeights q Zr ∈ 𝓝 l := mem_interior_iff_mem_nhds.mp hInt
  have hOld (right : Bool) :
      joinedPhysical l r a w ρ right χr (d8ActualOldHorizontalBank q Zr false right ρ)
        =ᶠ[𝓝 l] joinedPhysical l r a w ρ right χr (x right) :=
    d8Conj_upperJoined_eventuallyEq D hχ hρ right hAxis
  have hLow := d8ActualLower_fixedStop_admit_axisStrip Q χr (d8ConjChart_axisGraph hχ) hρ
  have hAt : ∀ᶠ u in 𝓝 l, -u ∈ axisHeights q Z ∧
      ∃ d e : ℝ, d ∈ Icc (-q.η) q.η ∧ e ∈ Icc (-q.η) q.η ∧ d < 0 ∧ 0 < e ∧
        G false (-u) = χ (-u) + d ∧ G true (-u) = χ (-u) + e ∧
        signedHeight F χ (-sideSign true) (-u) d = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign true) (-u) e = q.c₁*ρ ∧
        ∀ b ∈ Icc d e, (F (shiftedPoint χ (-u) b)).re < 0 ∧
          2*(q.C₁*ρ) < ‖F (shiftedPoint χ (-u) b)‖ := by
    filter_upwards [hLow, hOld false, hOld true] with u hlow hl hr
    obtain ⟨hu, d, e, hd, he, hd₀, he₀, hdLow, heLow, hDL, hEL, hGuard⟩ := hlow
    have hy : -u ∈ axisHeights q Z := by
      change u ∈ axisHeights q (d8ConjugateChartFn Z) at hu
      rw [d8ConjChart_axisHeights] at hu
      obtain ⟨y, hy, hEq⟩ := hu
      change -y = u at hEq
      rwa [← hEq, neg_neg]
    have hXl : G false (-u) = χ (-u) + d := by
      change joinedPhysical l r a w ρ false χr (x false) (-(-u)) = χ (-u) + d
      rw [neg_neg]
      exact hl.symm.trans hdLow
    have hXr : G true (-u) = χ (-u) + e := by
      change joinedPhysical l r a w ρ true χr (x true) (-(-u)) = χ (-u) + e
      rw [neg_neg]
      exact hr.symm.trans heLow
    have hc (s : ℝ) : d8ConjugateChartFn F (shiftedPoint χr u s) =
        (starRingEnd ℂ) (F (shiftedPoint χ (-u) s)) := d8Conj_fixedStop_shifted_chart F χ u s
    have hs (s : ℝ) : signedHeight (d8ConjugateChartFn F) χr (-sideSign false) u s =
        signedHeight F χ (-sideSign true) (-u) s := by
      simp only [signedHeight, horizontalHeight, hc, Complex.conj_im]
      norm_num [sideSign]
    have hPhysL : signedHeight F χ (-sideSign true) (-u) d = -(q.c₁*ρ) :=
      (hs d).symm.trans hDL
    have hPhysR : signedHeight F χ (-sideSign true) (-u) e = q.c₁*ρ :=
      (hs e).symm.trans hEL
    refine ⟨hy, d, e, hd, he, hd₀, he₀, hXl, hXr, hPhysL, hPhysR, ?_⟩
    intro b hb
    have h := hGuard b hb
    rw [hc b, Complex.conj_re, Complex.norm_conj] at h
    exact h
  have hNeg : Tendsto (fun y : ℝ => -y) (𝓝 (-l)) (𝓝 l) := by
    simpa only [neg_neg] using
      (continuous_neg.continuousAt.tendsto :
        Tendsto (fun y : ℝ => -y) (𝓝 (-l)) (𝓝 (-(-l))))
  simpa only [neg_neg] using hNeg.eventually hAt

end Nuttall.DeficitI
