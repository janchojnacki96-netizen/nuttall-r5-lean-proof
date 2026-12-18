import Nuttall.DeficitICauchyConjugateReferenceChart
import Nuttall.DeficitICauchyActualOldHorizontalBankJets
import Nuttall.DeficitILensGlobalBlend

/-! Exact bank and support transport for the conjugate reference of
one actual upper chart. No assertion is made about the chosen height
section outside the attainable axis band. -/

noncomputable section

open Complex Set Filter
open scoped Topology ComplexConjugate
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Changing the endpoint sign swaps the model half-plane, not the
physical right/left bank label. The radial parameter is identical. -/
theorem d8Conj_upperHorizontalLine (m ξ : ℝ) (right : Bool) :
    conj (lensHorizontal m (endpointLensUpper true right) ξ) =
      lensHorizontal m (endpointLensUpper false right) ξ := by
  apply Complex.ext
  · simp only [Complex.conj_re,lensHorizontal_re]
  · simp only [Complex.conj_im,lensHorizontal_im]
    cases right <;> simp [endpointLensUpper,Bool.xor,lensHeight]

theorem d8Conj_upperHorizontalImage_mem
    {q : Scales} {Z : ℂ → ℂ} {ρ : ℝ} {right : Bool} {z : ℂ}
    (hz : z ∈ horizontalImage q Z true right ρ) :
    conj z ∈ horizontalImage q (d8ConjugateChartFn Z) false right ρ := by
  obtain ⟨ξ,hξ,hz⟩ := hz
  refine ⟨ξ,hξ,?_⟩
  change Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) ξ) = z at hz
  change d8ConjugateChartFn Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) ξ) =
    conj z
  rw [← d8Conj_upperHorizontalLine,d8ConjugateChartFn]
  simpa only [starRingEnd_apply,star_star] using congrArg (starRingEnd ℂ) hz

/-- Conjugation of the same chart realizes ordinate reflection on
exactly the same radial interval. -/
theorem d8ConjChart_axisHeights (q : Scales) (Z : ℂ → ℂ) :
    axisHeights q (d8ConjugateChartFn Z) = (fun y : ℝ => -y) '' axisHeights q Z := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨(Z (-(t : ℂ))).im,⟨t,ht,rfl⟩,?_⟩
    change -(Z (-(t : ℂ))).im = (d8ConjugateChartFn Z (-(t : ℂ))).im
    rw [d8ConjChart_negativeAxis,Complex.conj_im]
  · rintro ⟨y,⟨t,ht,rfl⟩,rfl⟩
    refine ⟨t,ht,?_⟩
    change (d8ConjugateChartFn Z (-(t : ℂ))).im = -(Z (-(t : ℂ))).im
    rw [d8ConjChart_negativeAxis,Complex.conj_im]

/-- On the attained reflected axis band, the canonical reference
bank is the original *upper* physical bank at the reversed ordinate.
Equality follows from the checked physical image injectivity at fixed
height, not from any globally chosen inverse outside its domain. -/
theorem d8Conj_upperOldBank_eq_on_axisHeights
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool)
    {u : ℝ} (hu : u ∈ axisHeights q (d8ConjugateChartFn Z)) :
    d8ActualOldHorizontalBank q (d8ConjugateChartFn Z) false right ρ u =
      d8ActualOldHorizontalBank q Z true right ρ (-u) := by
  obtain ⟨t,ht,rfl⟩ := hu
  let Q := d8Chart_conjugate D
  let y := (Z (-(t : ℂ))).im
  let u := (d8ConjugateChartFn Z (-(t : ℂ))).im
  let x := d8ActualOldHorizontalBank q Z true right ρ
  let X := d8ActualOldHorizontalBank q (d8ConjugateChartFn Z) false right ρ
  have huy : u = -y := by
    change (d8ConjugateChartFn Z (-(t : ℂ))).im = -(Z (-(t : ℂ))).im
    rw [d8ConjChart_negativeAxis,Complex.conj_im]
  have hx : graphPoint x y ∈ horizontalImage q Z true right ρ :=
    (d8ActualOldHorizontalBank_graphJet (tipUpper := true) D hχ hρ ht right).1
  have hX : graphPoint X u ∈ horizontalImage q (d8ConjugateChartFn Z) false right ρ :=
    (d8ActualOldHorizontalBank_graphJet (tipUpper := false) Q
      (d8ConjChart_axisGraph hχ) hρ ht right).1
  have hI : (graphPoint X u).im = (conj (graphPoint x y)).im := by
    simp [graphPoint,Complex.mul_im,huy]
  have H := Q.horizontalImage_height_injective false right hρ hX
    (d8Conj_upperHorizontalImage_mem hx) hI
  have hXx : X u = x y := by
    simpa [graphPoint,Complex.mul_re] using congrArg Complex.re H
  have hyu : -u = y := by rw [huy,neg_neg]
  change X u = x (-u)
  rwa [hyu]

/-- Transfer the actual upper splice as a germ, only where the
attainable band contains a full neighborhood. This is strong enough
for the first and second heights derivatives without a global
equality of inverse choices. -/
theorem d8Conj_upperJoined_eventuallyEq
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ l r a w u : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool)
    (hu : axisHeights q (d8ConjugateChartFn Z) ∈ 𝓝 u) :
    joinedPhysical l r a w ρ right (fun y => χ (-y))
      (d8ActualOldHorizontalBank q (d8ConjugateChartFn Z) false right ρ) =ᶠ[𝓝 u]
    joinedPhysical l r a w ρ right (fun y => χ (-y))
      (fun y => d8ActualOldHorizontalBank q Z true right ρ (-y)) := by
  filter_upwards [hu] with y hy
  have H := d8Conj_upperOldBank_eq_on_axisHeights D hχ hρ right hy
  simp only [joinedPhysical,physicalBlend_convex,H]

end Nuttall.DeficitI
