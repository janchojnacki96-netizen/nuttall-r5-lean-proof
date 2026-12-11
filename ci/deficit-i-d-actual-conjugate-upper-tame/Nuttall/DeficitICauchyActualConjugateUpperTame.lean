import Nuttall.DeficitICauchyConjugateUpperBanks
import Nuttall.DeficitICauchyActualReferenceTameFromChart

/-! The actual upper banks, in their own inward ordinate u=-y, have
the fixed-width caps of their own conjugate reference. Lebesgue
measure transport and reversal of orientation are separate statements. -/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

theorem d8ReflectHeight_volume_Icc (l r : ℝ) :
    MeasurePreserving (fun y : ℝ => -y)
      (volume.restrict (Icc (-r) (-l))) (volume.restrict (Icc l r)) := by
  have h : (fun y : ℝ => -y) ⁻¹' Icc l r = Icc (-r) (-l) := by
    ext y
    simp only [mem_preimage,mem_Icc]
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor <;> linarith only [h₁,h₂]
    · rintro ⟨h₁,h₂⟩
      constructor <;> linarith only [h₁,h₂]
  rw [← h]
  exact d8ReflectHeight_volume.restrict_preimage measurableSet_Icc

set_option backward.isDefEq.respectTransparency false in
theorem d8ReflectHeight_comp_hasDerivAt {x : ℝ → ℝ} {u d : ℝ}
    (hx : HasDerivAt x d (-u)) :
    HasDerivAt (fun y => x (-y)) (-d) u := by
  change HasDerivAt (x ∘ fun y : ℝ => -y) (-d) u
  exact (hx.comp u (d8ReflectHeight_hasDerivAt u)).congr_deriv (by simp only [mul_neg,mul_one])

/-- Actual upper same-chart splice, with every cap inherited from the
actual reflected lower-sign reference and without assuming an equality
to the separately chosen physical lower chart. All derivatives in
this result are in the inward coordinate u=-y. -/
theorem d8ActualUpperReference_tamePair_of_chart
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let χr := fun u => χ (-u)
    let xP := fun u => d8ActualOldHorizontalBank q Z true true ρ (-u)
    let xM := fun u => d8ActualOldHorizontalBank q Z true false ρ (-u)
    let P := joinedPhysical l r a w ρ true χr xP
    let M := joinedPhysical l r a w ρ false χr xM
    0 < w ∧ l < a ∧ a+w < r ∧ 0 < α ∧
      (∀ u ∈ Icc l r, (2*α)*ρ ≤ P u-M u ∧ P u-M u ≤ (2*β)*ρ ∧
        |deriv P u| ≤ BP ∧ |deriv M u| ≤ BP ∧
        |deriv (deriv P) u| ≤ KP ∧ |deriv (deriv M) u| ≤ KP) := by
  intro Zr w y₀ l a r α β B K BP KP χr xP xM P M
  let Q := d8Chart_conjugate D
  have H := d8ActualJoinedReference_tamePair_of_chart Q (d8ConjChart_axisGraph hχ) hρ hR
  have hW := d8AxisFixedWidth_admissible q
  have hg := d8Chart_axisWidthGuard Q hW.1 hW.2
  simp only [neg_neg,one_mul] at hg
  let y₁ := (Zr (-(q.t₁ : ℂ))).im
  refine ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,?_⟩
  intro u hu
  have hu₀ : y₀ < u := (show y₀ < l from hg.1).trans_le hu.1
  have hu₁ : u < y₁ := lt_of_le_of_lt hu.2 (show r < y₁ from hg.2.2.2.1)
  have hNear : axisHeights q Zr ∈ 𝓝 u := by
    rw [Q.axisHeights_eq_uIcc,uIcc_of_le ((hu₀.trans hu₁).le)]
    exact Icc_mem_nhds hu₀ hu₁
  let P₀ := joinedPhysical l r a w ρ true χr (d8ActualOldHorizontalBank q Zr false true ρ)
  let M₀ := joinedPhysical l r a w ρ false χr (d8ActualOldHorizontalBank q Zr false false ρ)
  have hP : P₀ =ᶠ[𝓝 u] P := d8Conj_upperJoined_eventuallyEq D hχ hρ true hNear
  have hM : M₀ =ᶠ[𝓝 u] M := d8Conj_upperJoined_eventuallyEq D hχ hρ false hNear
  rw [← hP.eq_of_nhds,← hM.eq_of_nhds,← hP.deriv_eq,← hM.deriv_eq,
    ← hP.deriv.deriv_eq,← hM.deriv.deriv_eq]
  exact H.2.2.2.2 u hu

end Nuttall.DeficitI
