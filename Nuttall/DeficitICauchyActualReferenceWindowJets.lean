import Nuttall.DeficitICauchyActualOldHorizontalBankJets
import Nuttall.DeficitICauchyCommonAxisFixedWidth

/-! The central zero graph and both old horizontal banks have the
actual jets on a strict fixed-width common reference window.
Central regularity is local here, not an assertion outside the band. -/

noncomputable section

open Complex Metric Set Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI

private theorem d8ChartAxis_zeroLevel_graph
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ t : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (ht : t ∈ Icc q.t₀ q.t₁) :
    let y := (Z (-(t : ℂ))).im
    let x := d8HorizontalLevelAbscissa q Z 0
    AnalyticAt ℝ x y ∧ graphPoint x y = Z (-(t : ℂ)) ∧
      ((fun s => (F (graphPoint x s)).im) =ᶠ[𝓝 y] fun _ => 0) := by
  intro y x
  have hz : d8HorizontalModel 0 (-t) = -(t : ℂ) := by simp [d8HorizontalModel]
  have ht₀ : 0 ≤ t := q.t₀_pos.le.trans ht.1
  have htS : -(t : ℂ) ∈ ball (0 : ℂ) q.S := by
    simpa only [mem_ball,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht₀] using
      ht.2.trans_lt q.t₁_lt_S
  have hu : -t ∈ d8HorizontalModelZone q 0 := by
    change d8HorizontalModel 0 (-t) ∈ ball (0 : ℂ) q.S
    rwa [hz]
  have hye : d8HorizontalModelHeight Z 0 (-t) = y := by simp [d8HorizontalModelHeight,hz,y]
  have H := d8HorizontalLevelAbscissa_local D hu
  change AnalyticAt ℝ x (d8HorizontalModelHeight Z 0 (-t)) ∧
    graphPoint x (d8HorizontalModelHeight Z 0 (-t)) = Z (d8HorizontalModel 0 (-t)) ∧
    ((fun s => (F (graphPoint x s)).im) =ᶠ[𝓝 (d8HorizontalModelHeight Z 0 (-t))] fun _ => 0) at H
  rwa [hye,hz] at H

/-- The central graph equals the true local height graph of level zero.
A full neighboring axis band is required, as is available inside the
fixed-width guarded interval, but not assumed at its ambient endpoints. -/
theorem d8ChartAxis_centralGraphJet
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ t : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) {χ : ℝ → ℝ}
    (hχ : ∀ r ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(r : ℂ))).im = Z (-(r : ℂ)))
    (ht : t ∈ Icc q.t₀ q.t₁) :
    let y := (Z (-(t : ℂ))).im
    axisHeights q Z ∈ 𝓝 y →
    D8RealJetBoundAt χ (deriv χ) (deriv (deriv χ) y) y
      (q.U/q.m) (q.K*(1+(q.U/q.m)^2)/q.m) := by
  intro y hNear
  let x := d8HorizontalLevelAbscissa q Z 0
  have hLevel := d8ChartAxis_zeroLevel_graph D ht
  have hA₀ : AnalyticAt ℝ x y := hLevel.1
  have hNear' : ∀ᶠ s in 𝓝 y, s ∈ axisHeights q Z := hNear
  have hEq : x =ᶠ[𝓝 y] χ := hNear'.mono fun s hs => by
    obtain ⟨r,hr,rfl⟩ := hs
    have H := (d8ChartAxis_zeroLevel_graph D hr).2.1.trans (hχ r hr).symm
    simpa [graphPoint,Complex.mul_re] using congrArg Complex.re H
  have hA : AnalyticAt ℝ χ y := hA₀.congr hEq
  have hLev : (fun s => (F (graphPoint χ s)).im) =ᶠ[𝓝 y] fun _ => 0 := by
    have hOld : (fun s => (F (graphPoint x s)).im) =ᶠ[𝓝 y] fun _ => 0 := hLevel.2.2
    filter_upwards [hEq,hOld] with s hs hOld'
    change (F (graphPoint χ s)).im = 0
    simpa only [graphPoint,hs] using hOld'
  have hZero : (0 : ℝ) ∈ Icc (-q.η) q.η := ⟨neg_nonpos.mpr q.η_pos.le,q.η_pos.le⟩
  have hχW : graphPoint χ y = Z (-(t : ℂ)) + ((0 : ℝ) : ℂ) := by simpa only [ofReal_zero,add_zero] using hχ t ht
  have hN : ∀ᶠ s in 𝓝 y, graphPoint χ s ∈ closedBall A q.R := hNear'.mono fun s hs => by
    obtain ⟨r,hr,rfl⟩ := hs
    rw [hχ r hr]
    simpa only [ofReal_zero,add_zero] using D.strip_mem hr hZero
  have hDeriv : ∀ᶠ s in 𝓝 y, HasDerivAt χ (deriv χ s) s :=
    hA.eventually_analyticAt.mono fun _ ha => ha.differentiableAt.hasDerivAt
  have hDD : HasDerivAt (deriv χ) (deriv (deriv χ) y) y := hA.deriv.differentiableAt.hasDerivAt
  have H := d8ChartHeightGraph_levelJet_bounds D ht hZero hχW (hDeriv.and hN) hDD hLev
  exact ⟨hDeriv,hDD,H.2.2.2.1,H.2.2.2.2⟩

/-- All three jet inputs for the strict fixed-width tame reference
window, with the original graph χ and the two canonical old banks.
The same hχ from the actual chart is used throughout. -/
theorem d8ActualReference_windowJetData
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let r := y₀+4*w
    let P := d8ActualOldHorizontalBank q Z false true ρ
    let M := d8ActualOldHorizontalBank q Z false false ρ
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    ∀ y ∈ Icc l r,
      graphPoint P y ∈ horizontalImage q Z false true ρ ∧
      graphPoint M y ∈ horizontalImage q Z false false ρ ∧
      D8RealJetBoundAt P (deriv P) (deriv (deriv P) y) y B K ∧
      D8RealJetBoundAt M (deriv M) (deriv (deriv M) y) y B K ∧
      D8RealJetBoundAt χ (deriv χ) (deriv (deriv χ) y) y B K := by
  intro w y₀ l r P M B K y hy
  let y₁ := (Z (-(q.t₁ : ℂ))).im
  have hW := d8AxisFixedWidth_admissible q
  have hGuard := d8Chart_axisWidthGuard D hW.1 hW.2
  simp only [neg_neg,one_mul] at hGuard
  have hy₀ : y₀ < y := (show y₀ < l from hGuard.1).trans_le hy.1
  have hy₁ : y < y₁ := lt_of_le_of_lt hy.2 (show r < y₁ from hGuard.2.2.2.1)
  have hNear : axisHeights q Z ∈ 𝓝 y := by
    rw [D.axisHeights_eq_uIcc,uIcc_of_le ((hy₀.trans hy₁).le)]
    exact Icc_mem_nhds hy₀ hy₁
  have hMem : y ∈ axisHeights q Z := mem_of_mem_nhds hNear
  obtain ⟨t,ht,rfl⟩ := hMem
  have hP := d8ActualOldHorizontalBank_graphJet (tipUpper := false) D hχ hρ ht true
  have hM := d8ActualOldHorizontalBank_graphJet (tipUpper := false) D hχ hρ ht false
  exact ⟨hP.1,hM.1,hP.2,hM.2,d8ChartAxis_centralGraphJet D hχ ht hNear⟩

end Nuttall.DeficitI
