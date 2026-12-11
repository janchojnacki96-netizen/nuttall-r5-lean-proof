import Nuttall.DeficitICauchyActualFixedStopRailClearance

/-! Literal endpoint and joined-graph labels on both cofinal horizontal
approaches to each true fixed-stop rail. These are horizontal views
at a fixed physical height, not arclength normal directions. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

set_option autoImplicit false

def D8FixedStopHorizontalLabel
    (q : Scales) (F : ℂ → ℂ) (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ) (tip : Bool)
    (y ρ e : ℝ) (label : Option Bool) : Prop :=
  let w := shiftedPoint χ y e
  endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ q.c₁ q.C₁) (F w) = label ∧
    openedGraphLipRegion (G false) (G true) χ w = label

/-- In left-to-right offset order: exterior, left lip interior,
right lip interior, exterior. The two contacts are not in these
one-sided approach filters. -/
def D8FixedStopHorizontalBankLabels
    (q : Scales) (F : ℂ → ℂ) (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ) (tip : Bool)
    (y ρ a b : ℝ) : Prop :=
  (∀ᶠ e in 𝓝[<] a, D8FixedStopHorizontalLabel q F χ G tip y ρ e none) ∧
  (∀ᶠ e in 𝓝[>] a, D8FixedStopHorizontalLabel q F χ G tip y ρ e (some true)) ∧
  (∀ᶠ e in 𝓝[<] b, D8FixedStopHorizontalLabel q F χ G tip y ρ e (some false)) ∧
  (∀ᶠ e in 𝓝[>] b, D8FixedStopHorizontalLabel q F χ G tip y ρ e none)

private theorem d8EndpointProfile_axis_rail_label_formulas
    {q : Scales} {F F₁ : ℂ → ℂ} {χ : ℝ → ℝ} {G : Bool → ℝ → ℝ} {Y : Set ℝ}
    {tip : Bool} {y ρ a b e : ℝ}
    (B : HorizontalStrip F F₁ χ Y (-sideSign tip) q.η q.m q.M)
    (hy : y ∈ Y) (hρ : 0 < ρ) (hSmall : 2*q.c₁ ≤ q.C₁)
    (ha : a ∈ Icc (-q.η) q.η) (hb : b ∈ Icc (-q.η) q.η)
    (he : e ∈ Icc (-q.η) q.η)
    (hL : G false y = χ y + a) (hR : G true y = χ y + b)
    (hA : signedHeight F χ (-sideSign tip) y a = -(q.c₁*ρ))
    (hB : signedHeight F χ (-sideSign tip) y b = q.c₁*ρ)
    (hRe : (F (shiftedPoint χ y e)).re < 0)
    (hRad : 2*(q.C₁*ρ) < ‖F (shiftedPoint χ y e)‖)
    (hIm : (F (shiftedPoint χ y e)).im ≠ 0) :
    let w := shiftedPoint χ y e
    endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ q.c₁ q.C₁) (F w) =
        (if a < e ∧ e < 0 then some true
          else if 0 < e ∧ e < b then some false else none) ∧
      openedGraphLipRegion (G false) (G true) χ w =
        (if e < a ∨ b < e then none else if e < 0 then some true else some false) := by
  intro w
  let s := signedHeight F χ (-sideSign tip) y
  have hZero : (0 : ℝ) ∈ Icc (-q.η) q.η := ⟨neg_nonpos.mpr q.η_pos.le, q.η_pos.le⟩
  have hs₀ : s 0 = 0 := by simp [s, signedHeight, B.zero_height y hy]
  obtain ⟨_, _, hAs⟩ := horizontalStrip_signedHeight_margin B hy ha he
  obtain ⟨_, hsB, _⟩ := horizontalStrip_signedHeight_margin B hy hb he
  obtain ⟨_, hsNeg, hsPos⟩ := horizontalStrip_signedHeight_margin B hy hZero he
  have hsA : s a = -(q.c₁*ρ) := hA
  have hsB' : s b = q.c₁*ρ := hB
  have hA' : s a < s e ↔ a < e := hAs
  have hB' : s e < s b ↔ e < b := hsB
  have hN' : s e < s 0 ↔ e < 0 := hsNeg
  have hP' : s 0 < s e ↔ 0 < e := hsPos
  rw [hsA] at hA'
  rw [hsB'] at hB'
  rw [hs₀] at hN' hP'
  refine ⟨?_, ?_⟩
  · rw [endpointTwoLipAngularRegion_profile_horizontal hρ q.c₁_pos hSmall tip hRad.le hRe hIm,
      endpointHorizontalStripRegion_eq_signed_height]
    change (if -(q.c₁*ρ) < s e ∧ s e < 0 then some true
      else if 0 < s e ∧ s e < q.c₁*ρ then some false else none) = _
    simp only [hA', hB', hN', hP']
  · have hwR : w.re = χ y + e := by simp [w, shiftedPoint, graphPoint, Complex.mul_re]
    have hwI : w.im = y := by simp [w, shiftedPoint, graphPoint, Complex.mul_im]
    have hLeft : w.re < G false w.im ↔ e < a := by
      rw [hwR, hwI, hL]
      exact add_lt_add_iff_left _
    have hRight : G true w.im < w.re ↔ b < e := by
      rw [hwR, hwI, hR]
      exact add_lt_add_iff_left _
    have hCut : w.re < χ w.im ↔ e < 0 := by
      rw [hwR, hwI]
      constructor <;> intro H <;> linarith only [H]
    simp only [openedGraphLipRegion, hLeft, hRight, hCut]

/-- At one common physical height the actual offset-open chart guards
give the cofinal literal labels, including both exterior limits. -/
theorem d8Axis_fixedStop_horizontal_bank_labels
    {q : Scales} {F F₁ : ℂ → ℂ} {χ : ℝ → ℝ} {G : Bool → ℝ → ℝ} {Y : Set ℝ}
    {tip : Bool} {y ρ a b : ℝ}
    (B : HorizontalStrip F F₁ χ Y (-sideSign tip) q.η q.m q.M)
    (hy : y ∈ Y) (hρ : 0 < ρ) (hSmall : 2*q.c₁ ≤ q.C₁)
    (ha₀ : a < 0) (hb₀ : 0 < b)
    (hL : G false y = χ y + a) (hR : G true y = χ y + b)
    (hA : signedHeight F χ (-sideSign tip) y a = -(q.c₁*ρ))
    (hB : signedHeight F χ (-sideSign tip) y b = q.c₁*ρ)
    (hAO : D8FixedStopBankOpen q F χ y ρ a) (hBO : D8FixedStopBankOpen q F χ y ρ b) :
    D8FixedStopHorizontalBankLabels q F χ G tip y ρ a b := by
  have hNear (d : ℝ)
      (hd : d ∈ Ioo (-q.η) q.η ∧ (F (shiftedPoint χ y d)).re < 0 ∧
        2*(q.C₁*ρ) < ‖F (shiftedPoint χ y d)‖ ∧ (F (shiftedPoint χ y d)).im ≠ 0) :=
    d8EndpointProfile_axis_rail_label_formulas B hy hρ hSmall
      ⟨hAO.1.1.le, hAO.1.2.le⟩ ⟨hBO.1.1.le, hBO.1.2.le⟩
      ⟨hd.1.1.le, hd.1.2.le⟩ hL hR hA hB hd.2.1 hd.2.2.1 hd.2.2.2
  have hNA : ∀ᶠ d in 𝓝 a, d < 0 := Iio_mem_nhds ha₀
  have hPB : ∀ᶠ d in 𝓝 b, 0 < d := Ioi_mem_nhds hb₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hSide : ∀ᶠ d in 𝓝[<] a, d < a := self_mem_nhdsWithin
    filter_upwards [hSide, hNA.filter_mono nhdsWithin_le_nhds,
      hAO.2.filter_mono nhdsWithin_le_nhds] with d hda hd₀ hd
    obtain ⟨hE, hG⟩ := hNear d hd
    exact ⟨by simpa [not_lt_of_ge hda.le, not_lt_of_ge hd₀.le] using hE,
      by simpa [hda] using hG⟩
  · have hSide : ∀ᶠ d in 𝓝[>] a, a < d := self_mem_nhdsWithin
    filter_upwards [hSide, hNA.filter_mono nhdsWithin_le_nhds,
      hAO.2.filter_mono nhdsWithin_le_nhds] with d had hd₀ hd
    obtain ⟨hE, hG⟩ := hNear d hd
    have hdb : d < b := hd₀.trans hb₀
    exact ⟨by simpa [had, hd₀] using hE,
      by simpa [not_lt_of_ge had.le, not_lt_of_ge hdb.le, hd₀] using hG⟩
  · have hSide : ∀ᶠ d in 𝓝[<] b, d < b := self_mem_nhdsWithin
    filter_upwards [hSide, hPB.filter_mono nhdsWithin_le_nhds,
      hBO.2.filter_mono nhdsWithin_le_nhds] with d hdb hd₀ hd
    obtain ⟨hE, hG⟩ := hNear d hd
    have had : a < d := ha₀.trans hd₀
    exact ⟨by simpa [not_lt_of_ge hd₀.le, hd₀, hdb] using hE,
      by simpa [not_lt_of_ge had.le, not_lt_of_ge hdb.le, not_lt_of_ge hd₀.le] using hG⟩
  · have hSide : ∀ᶠ d in 𝓝[>] b, b < d := self_mem_nhdsWithin
    filter_upwards [hSide, hPB.filter_mono nhdsWithin_le_nhds,
      hBO.2.filter_mono nhdsWithin_le_nhds] with d hbd hd₀ hd
    obtain ⟨hE, hG⟩ := hNear d hd
    exact ⟨by simpa [not_lt_of_ge hd₀.le, not_lt_of_ge hbd.le] using hE,
      by simpa [hbd] using hG⟩

set_option maxHeartbeats 900000 in
private theorem d8FixedStop_horizontalLabels_of_railClearance
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ y₀ : ℝ} (hρ : 0 < ρ) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hNear : ∀ᶠ y in 𝓝 y₀, y ∈ axisHeights q Z ∧
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ G false y = χ y + a ∧ G true y = χ y + b ∧
        signedHeight F χ (-sideSign tip) y a = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign tip) y b = q.c₁*ρ ∧
        D8FixedStopBankOpen q F χ y ρ a ∧ D8FixedStopBankOpen q F χ y ρ b) :
    ∀ᶠ y in 𝓝 y₀, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      G false y = χ y + a ∧ G true y = χ y + b ∧
      D8FixedStopHorizontalBankLabels q F χ G tip y ρ a b := by
  have B := D.horizontalStrip_of_axis χ hχ
  filter_upwards [hNear] with y hy
  obtain ⟨hy, a, b, ha, hb, hL, hR, hA, hB, hAO, hBO⟩ := hy
  exact ⟨a, b, ha, hb, hL, hR,
    d8Axis_fixedStop_horizontal_bank_labels B hy hρ hSmall ha hb hL hR hA hB hAO hBO⟩

theorem d8ActualLower_fixedStop_cofinal_horizontal_bank_labels
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1))
    (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let a := y₀ + 2*w
    let r := y₀ + 4*w
    let G := fun (right : Bool) => joinedPhysical l r a w ρ right χ
      (d8ActualOldHorizontalBank q Z false right ρ)
    ∀ᶠ y in 𝓝 l, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      G false y = χ y + a ∧ G true y = χ y + b ∧
      D8FixedStopHorizontalBankLabels q F χ G false y ρ a b := by
  intro w y₀ l a r G
  exact d8FixedStop_horizontalLabels_of_railClearance D χ G hχ hρ.1 hSmall
    (d8ActualLower_fixedStop_twoSided_rail_clearance D χ hχ hρ)

theorem d8ActualUpper_fixedStop_cofinal_horizontal_bank_labels
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1)
    (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let a := y₀ + 2*w
    let r := y₀ + 4*w
    let χr := fun u => χ (-u)
    let x := fun (right : Bool) u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let G := fun (right : Bool) y => joinedPhysical l r a w ρ right χr (x right) (-y)
    ∀ᶠ y in 𝓝 (-l), ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      G false y = χ y + a ∧ G true y = χ y + b ∧
      D8FixedStopHorizontalBankLabels q F χ G true y ρ a b := by
  intro Zr w y₀ l a r χr x G
  exact d8FixedStop_horizontalLabels_of_railClearance D χ G hχ hρ.1 hSmall
    (d8ActualUpper_fixedStop_twoSided_rail_clearance D χ hχ hρ)

end Nuttall.DeficitI
