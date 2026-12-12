import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitICauchyActualCentralNativeShortSources
import Nuttall.DeficitICauchyActualUpperRegularGraph

/-! The exact lower and upper splice parents of a stopped lip are
subdivided into native arclength sources. Their original physical
ordinate (and not the upper inward coordinate) defines the source
direction. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

private theorem d8NativeHeight_shortSources_of_regular
    {g : ℝ → ℝ} {v w : ℝ → ℂ} {lo a b hi K V R ρ Lmax : ℝ}
    (D : CauchyRegularCurveData (graphPoint g) v w lo a b hi 1 K V)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hLen : V*(b-a) ≤ Lmax) :
    ∃ N : D8NativeCentralCells (graphPoint g) a b ρ,
      (N.count : ℝ) ≤ (R+Lmax*max ((2*K/(1:ℝ)^2)*R) 1)/ρ ∧
      CauchyPhysicalGraphHeightBudget N.parentPoint g N.parentLength a b V := by
  let L := cauchyCurveArclength v a b
  let γ := cauchyCurveArclengthParam (graphPoint g) v a lo hi
  let ν := cauchyCurveArclengthTangent v a lo hi
  let κ := 2*K/(1:ℝ)^2
  let κρ := cauchyArcScaleCurvature κ ρ
  have H : CauchyBoundedCurvatureArcData γ ν κ L := D.arclengthParam
  have hL : 0 ≤ L := H.toFiniteArcData.length_nonneg
  have hψ : InjOn (graphPoint g) (Icc a b) := by
    intro s hs t ht he
    simpa [graphPoint,Complex.mul_im] using congrArg Complex.im he
  have hγ : InjOn γ (Icc 0 L) := by
    intro s hs t ht he
    exact D.inverse_strictMonoOn.injOn hs ht (hψ (D.inverse_mem hs) (D.inverse_mem ht) he)
  let T : D8NativeShortSubdivision γ ν κρ L :=
    d8NativeShortSubdivision_of_existing hL hγ
      (fun i => cauchyArcSubdivision_pieces (H.scaleSubdivision_curvature ρ) i)
  let N : D8NativeCentralCells (graphPoint g) a b ρ :=
    { count := cauchyArcSubdivision_count κρ L
      length := cauchyArcSubdivision_length κρ L
      length_le_scale := ⟨cauchyArcSubdivision_length_nonneg κρ hL,
        cauchyArcScaleSubdivision_length_le κ hρ hL⟩
      source := T.source
      support := T.support
      carrier := T.carrier.trans D.arclengthParam_image
      injective := T.injective
      ownNormalMiss := T.ownNormalMiss
      finiteContacts := T.finiteContacts
      parentPoint := γ
      parentTangent := ν
      parentLength := L
      curvature := κρ
      offset := cauchyArcSubdivision_start κρ L
      parentCarrier := D.arclengthParam_image
      cellChart := T.cellChart }
  exact ⟨N,cauchyArcScaleSubdivision_count_le H.curvature_nonneg hL hρ hρR
    (D.length_bounds.2.trans hLen),D.physicalGraphHeightBudget⟩

/-- Exact true short-cell subdivisions of both actual fixed splices,
using the native curvature and the common fixed guard width. Both
parent lengths use the upper bound 3w(BP+1), independently of ρ. -/
theorem d8ActualFixedWindow_nativeSpliceShortSourcesWithHeightBudgets
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) (right : Bool) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q W false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let cap := R+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R) 1
    ∃ (NL : D8NativeCentralCells (graphPoint gL) lL rL ρ)
      (NU : D8NativeCentralCells (graphPoint gU) (-rU) (-lU) ρ),
      (NL.count : ℝ) ≤ cap/ρ ∧ (NU.count : ℝ) ≤ cap/ρ ∧
      CauchyPhysicalGraphHeightBudget NL.parentPoint gL NL.parentLength lL rL (BP+1) ∧
      CauchyPhysicalGraphHeightBudget NU.parentPoint gU NU.parentLength (-rU) (-lU) (BP+1) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU β B K BP KP cap
  have DL' := d8ActualReference_regularGraph DL hχL hρ hR right
  have DU' := d8ActualUpper_regularGraph DU hχU hρ hR right
  have hL : (BP+1)*(rL-lL) ≤ (BP+1)*(3*w) := by
    have e : rL-lL = 3*w := by dsimp only [rL,lL]; ring
    rw [e]
  have hU : (BP+1)*((-lU)-(-rU)) ≤ (BP+1)*(3*w) := by
    have e : (-lU)-(-rU) = 3*w := by dsimp only [rU,lU]; ring
    rw [e]
  obtain ⟨NL,hNL,hBL⟩ := d8NativeHeight_shortSources_of_regular DL' hρ.1 hR hL
  obtain ⟨NU,hNU,hBU⟩ := d8NativeHeight_shortSources_of_regular DU' hρ.1 hR hU
  exact ⟨NL,NU,hNL,hNU,hBL,hBU⟩

theorem d8ActualFixedWindow_nativeSpliceShortSources
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) (right : Bool) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q W false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let cap := R+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R) 1
    ∃ (NL : D8NativeCentralCells (graphPoint gL) lL rL ρ)
      (NU : D8NativeCentralCells (graphPoint gU) (-rU) (-lU) ρ),
      (NL.count : ℝ) ≤ cap/ρ ∧ (NU.count : ℝ) ≤ cap/ρ := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU β B K BP KP cap
  obtain ⟨NL,NU,hNL,hNU,_,_⟩ := d8ActualFixedWindow_nativeSpliceShortSourcesWithHeightBudgets
    DU DL hχL hχU hρ hR right
  exact ⟨NL,NU,hNL,hNU⟩

end Nuttall.DeficitI
