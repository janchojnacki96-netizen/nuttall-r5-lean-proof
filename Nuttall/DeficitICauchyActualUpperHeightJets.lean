import Nuttall.DeficitICauchyActualReferenceJoinedDerivatives
import Nuttall.DeficitICauchyUpperHeightDerivativeReflection

/-! Transport the joined jets of the same-chart reference to the
actual upper bank in its original, increasing physical height. -/

noncomputable section

open Complex Set Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- True jets for the actual upper splice in its inward coordinate,
using only equality of germs strictly inside the attainable axis band. -/
theorem d8ActualUpperReference_windowHasDerivAt
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let χr := fun u => χ (-u)
    let x := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let G := joinedPhysical l r a w ρ right χr x
    ∀ u ∈ Icc l r, HasDerivAt G (deriv G u) u ∧
      HasDerivAt (deriv G) (deriv (deriv G) u) u := by
  intro Zr w y₀ l a r χr x G u hu
  let Q := d8Chart_conjugate D
  let y₁ := (Zr (-(q.t₁ : ℂ))).im
  have hW := d8AxisFixedWidth_admissible q
  have hg := d8Chart_axisWidthGuard Q hW.1 hW.2
  simp only [neg_neg,one_mul] at hg
  have hu₀ : y₀ < u := (show y₀ < l from hg.1).trans_le hu.1
  have hu₁ : u < y₁ := lt_of_le_of_lt hu.2 (show r < y₁ from hg.2.2.2.1)
  have hNear : axisHeights q Zr ∈ 𝓝 u := by
    rw [Q.axisHeights_eq_uIcc,uIcc_of_le ((hu₀.trans hu₁).le)]
    exact Icc_mem_nhds hu₀ hu₁
  let G₀ := joinedPhysical l r a w ρ right χr (d8ActualOldHorizontalBank q Zr false right ρ)
  have he : G₀ =ᶠ[𝓝 u] G := d8Conj_upperJoined_eventuallyEq D hχ hρ right hNear
  have H : HasDerivAt G₀ (deriv G₀ u) u ∧
      HasDerivAt (deriv G₀) (deriv (deriv G₀) u) u :=
    d8ActualReference_windowHasDerivAt Q (d8ConjChart_axisGraph hχ) hρ right u hu
  exact ⟨(H.1.congr_of_eventuallyEq he.symm).differentiableAt.hasDerivAt,
    (H.2.congr_of_eventuallyEq he.deriv.symm).differentiableAt.hasDerivAt⟩

/-- Reversal transports genuine endpoint jets at both endpoints,
not just at interior points of a physical height range. -/
theorem d8ReflectHeight_hasDerivAt_pair_on
    {l r : ℝ} {G : ℝ → ℝ}
    (hG : ∀ u ∈ Icc l r, HasDerivAt G (deriv G u) u ∧
      HasDerivAt (deriv G) (deriv (deriv G) u) u) :
    let P := fun y => G (-y)
    ∀ y ∈ Icc (-r) (-l),
      HasDerivAt P (deriv P y) y ∧
      HasDerivAt (deriv P) (deriv (deriv P) y) y ∧
      |deriv P y| = |deriv G (-y)| ∧ deriv (deriv P) y = deriv (deriv G) (-y) := by
  intro P y hy
  have hu : -y ∈ Icc l r :=
    ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have h₁ := d8ReflectHeight_comp_hasDerivAt (hG (-y) hu).1
  have h₂ := d8ReflectHeight_comp_second_hasDerivAt (hG (-y) hu).2
  refine ⟨h₁.differentiableAt.hasDerivAt,h₂.differentiableAt.hasDerivAt,?_,h₂.deriv⟩
  rw [h₁.deriv,abs_neg]

end Nuttall.DeficitI
