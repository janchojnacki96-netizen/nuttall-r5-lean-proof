import Nuttall.DeficitICauchyActualFixedStopPhysicalPointReceipts

/-! Specialize the physical point receipts to the exact two fixed
stops and the literal stopped-lip graphs. The point conditions are
common to the cofinal label and H-limit consumers. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open scoped Topology

set_option autoImplicit false

def D8FixedStopPhysicalRailReceipts
    (q : Scales) (a b : ℝ) (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ) (y ρ : ℝ) : Prop :=
  y ∈ Ioo (-b) b ∧ ∀ right : Bool,
    graphPoint (G right) y ∉ range (physicalMomentPoint a b χ) ∧
      a - q.c₁*ρ/q.m ≤ (graphPoint (G right) y).re

set_option maxHeartbeats 900000 in
private theorem d8ActualFixedStop_physicalRailReceipts_of_clearance
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    {a b ρ y₀ : ℝ} (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ)
    (hTip : A.im = sideSign tip*b) (hDepth : q.V*q.S ≤ b)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ t ∈ Ioo (-b) b, a < χ t)
    (hρ : 0 < ρ)
    (hNear : ∀ᶠ y in 𝓝 y₀, y ∈ axisHeights q Z ∧
      ∃ eL eR : ℝ, eL < 0 ∧ 0 < eR ∧
        G false y = χ y + eL ∧ G true y = χ y + eR ∧
        signedHeight F χ (-sideSign tip) y eL = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign tip) y eR = q.c₁*ρ ∧
        D8FixedStopBankOpen q F χ y ρ eL ∧ D8FixedStopBankOpen q F χ y ρ eR) :
    ∀ᶠ y in 𝓝 y₀, D8FixedStopPhysicalRailReceipts q a b χ G y ρ := by
  have hμ : 0 ≤ q.c₁*ρ := (mul_pos q.c₁_pos hρ).le
  filter_upwards [hNear] with y hy
  obtain ⟨hy, eL, eR, _, _, hL, hR, hLA, hRA, hLO, hRO⟩ := hy
  have hLp := d8ActualAxis_graph_rail_point_receipts D hTip hDepth hχ hEnds hRight hy hρ
    ⟨hLO.1.1.le, hLO.1.2.le⟩ hL (by rw [hLA, abs_neg, abs_of_nonneg hμ])
  have hRp := d8ActualAxis_graph_rail_point_receipts D hTip hDepth hχ hEnds hRight hy hρ
    ⟨hRO.1.1.le, hRO.1.2.le⟩ hR (by rw [hRA, abs_of_nonneg hμ])
  refine ⟨hLp.1, ?_⟩
  intro right
  cases right
  · exact hLp.2.2
  · exact hRp.2.2

theorem d8ActualLower_fixedStop_physicalRailReceipts
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    {a b ρ : ℝ} (D : Chart q A F F₁ F₂ Z Z₁ (-1)) (χ : ℝ → ℝ)
    (hTip : A.im = -b) (hDepth : q.V*q.S ≤ b)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ t ∈ Ioo (-b) b, a < χ t)
    (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let m := y₀ + 2*w
    let r := y₀ + 4*w
    let G := fun (right : Bool) => joinedPhysical l r m w ρ right χ
        (d8ActualOldHorizontalBank q Z false right ρ)
    ∀ᶠ y in 𝓝 l, D8FixedStopPhysicalRailReceipts q a b χ G y ρ := by
  intro w y₀ l m r G
  have hTip' : A.im = sideSign false*b := by simpa [sideSign] using hTip
  exact d8ActualFixedStop_physicalRailReceipts_of_clearance (tip := false) D χ G
    hTip' hDepth hχ hEnds hRight hρ.1 (d8ActualLower_fixedStop_twoSided_rail_clearance D χ hχ hρ)

theorem d8ActualUpper_fixedStop_physicalRailReceipts
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    {a b ρ : ℝ} (D : Chart q A F F₁ F₂ Z Z₁ 1) (χ : ℝ → ℝ)
    (hTip : A.im = b) (hDepth : q.V*q.S ≤ b)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ t ∈ Ioo (-b) b, a < χ t)
    (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let m := y₀ + 2*w
    let r := y₀ + 4*w
    let χr := fun s => χ (-s)
    let x := fun (right : Bool) s => d8ActualOldHorizontalBank q Z true right ρ (-s)
    let G := fun (right : Bool) y => joinedPhysical l r m w ρ right χr (x right) (-y)
    ∀ᶠ y in 𝓝 (-l), D8FixedStopPhysicalRailReceipts q a b χ G y ρ := by
  intro Zr w y₀ l m r χr x G
  have hTip' : A.im = sideSign true*b := by simpa [sideSign] using hTip
  exact d8ActualFixedStop_physicalRailReceipts_of_clearance (tip := true) D χ G
    hTip' hDepth hχ hEnds hRight hρ.1 (d8ActualUpper_fixedStop_twoSided_rail_clearance D χ hχ hρ)

/-- If the existing tube margin covers this chart's offset loss, both
literal graph points simultaneously satisfy the physical H inputs.
No relationship between independent physical scale choices is used. -/
theorem D8FixedStopPhysicalRailReceipts.point_input_of_tube
    {q : Scales} {a b δ Kmax d ρ M P y : ℝ} {χ : ℝ → ℝ} {G : Bool → ℝ → ℝ}
    (H : D8FixedStopPhysicalRailReceipts q a b χ G y ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M P (curvedCut b χ))
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hRatio : q.c₁ ≤ (M+1)*q.m) (right : Bool) :
    graphPoint (G right) y ∉ range (physicalMomentPoint a b χ) ∧
      P < d*(graphPoint (G right) y).re := by
  obtain ⟨hOff, hRe⟩ := H.2 right
  exact ⟨hOff, d8ActualAxis_rail_scaled_clearance_of_tube HT hd hρ hRatio hRe⟩

end Nuttall.DeficitI
