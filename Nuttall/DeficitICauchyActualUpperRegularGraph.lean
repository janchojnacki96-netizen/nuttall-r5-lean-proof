import Nuttall.DeficitICauchyActualReferenceRegularGraph
import Nuttall.DeficitICauchyActualUpperHeightJets

/-! Actual upper regular curve data in original upward physical
height. The lower-sign chart used internally is the conjugate of this
same chart, not a separately obtained physical lower chart. -/

noncomputable section

open Complex Set Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Transfer ambient real derivative germs, not just pointwise
values, from the same-chart reference to the literal upper splice. -/
theorem d8ActualUpperReference_axisBandHasDerivAt
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let y₁ := (Zr (-(q.t₁ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let χr := fun u => χ (-u)
    let x := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let Gr := joinedPhysical l r a w ρ right χr x
    ∀ u ∈ Ioo y₀ y₁, HasDerivAt Gr (deriv Gr u) u ∧
      HasDerivAt (deriv Gr) (deriv (deriv Gr) u) u := by
  intro Zr w y₀ y₁ l a r χr x Gr u hu
  let Q := d8Chart_conjugate D
  have hNear : axisHeights q Zr ∈ 𝓝 u := by
    rw [Q.axisHeights_eq_uIcc,uIcc_of_le ((hu.1.trans hu.2).le)]
    exact Icc_mem_nhds hu.1 hu.2
  let G₀ := joinedPhysical l r a w ρ right χr (d8ActualOldHorizontalBank q Zr false right ρ)
  have he : G₀ =ᶠ[𝓝 u] Gr := d8Conj_upperJoined_eventuallyEq D hχ hρ right hNear
  have H : HasDerivAt G₀ (deriv G₀ u) u ∧
      HasDerivAt (deriv G₀) (deriv (deriv G₀) u) u :=
    d8ActualReference_axisBandHasDerivAt Q (d8ConjChart_axisGraph hχ) hρ right u hu
  exact ⟨(H.1.congr_of_eventuallyEq he.symm).differentiableAt.hasDerivAt,
    (H.2.congr_of_eventuallyEq he.deriv.symm).differentiableAt.hasDerivAt⟩

/-- The upper bank is a genuine regular curve in its own original
physical ordinate, with strict ambient endpoints, and with exactly
the same compact derivative caps used in its weighted cross pair. -/
theorem d8ActualUpper_regularGraph
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) (right : Bool) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let y₁ := (Zr (-(q.t₁ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let χr := fun u => χ (-u)
    let x := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let Gr := joinedPhysical l r a w ρ right χr x
    let G := fun y => Gr (-y)
    CauchyRegularCurveData (graphPoint G)
      (fun y => ((deriv G y : ℝ) : ℂ)+Complex.I)
      (fun y => ((deriv (deriv G) y : ℝ) : ℂ))
      (-y₁) (-r) (-l) (-y₀) 1 KP (BP+1) := by
  intro Zr w y₀ y₁ l a r β B K BP KP χr x Gr G
  let Q := d8Chart_conjugate D
  have hw := d8AxisFixedWidth_admissible q
  have H := d8Chart_axisWidthGuard Q hw.1 hw.2
  simp only [neg_neg,one_mul] at H
  have h₀ : y₀ < l := H.1
  have h₁ : r < y₁ := H.2.2.2.1
  have hlr : l ≤ r := by
    have hL : l < a := H.2.1
    have hU : a+w < r := H.2.2.1
    have hw₀ : 0 < w := hw.1
    linarith only [hL,hU,hw₀]
  have hDeriv := d8ActualUpperReference_axisBandHasDerivAt D hχ hρ right
  have hDC (y : ℝ) (hy : y ∈ Ioo (-y₁) (-y₀)) :
      HasDerivAt G (deriv G y) y ∧
      HasDerivAt (deriv G) (deriv (deriv G) y) y := by
    have hu : -y ∈ Ioo y₀ y₁ := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    have hG : HasDerivAt Gr (deriv Gr (-y)) (-y) ∧
        HasDerivAt (deriv Gr) (deriv (deriv Gr) (-y)) (-y) := hDeriv (-y) hu
    exact ⟨(d8ReflectHeight_comp_hasDerivAt hG.1).differentiableAt.hasDerivAt,
      (d8ReflectHeight_comp_second_hasDerivAt hG.2).differentiableAt.hasDerivAt⟩
  have hIn (y : ℝ) (hy : y ∈ Icc (-r) (-l)) : -y ∈ Icc l r :=
    ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hClosed := d8ReflectHeight_hasDerivAt_pair_on (G := Gr)
    (d8ActualUpperReference_windowHasDerivAt D hχ hρ right)
  have hCap := d8ActualUpperReference_tamePair_of_chart D hχ hρ hR
  refine d8HeightGraph_regular_of_trueJets (neg_lt_neg h₁) (neg_le_neg hlr) (neg_lt_neg h₀)
    hDC ?_ ?_
  · intro y hy
    rw [(hClosed y hy).2.2.1]
    have H₀ := hCap.2.2.2.2 (-y) (hIn y hy)
    cases right
    · exact H₀.2.2.2.1
    · exact H₀.2.2.1
  · intro y hy
    rw [(hClosed y hy).2.2.2]
    have H₀ := hCap.2.2.2.2 (-y) (hIn y hy)
    cases right
    · exact H₀.2.2.2.2.2
    · exact H₀.2.2.2.2.1

end Nuttall.DeficitI
