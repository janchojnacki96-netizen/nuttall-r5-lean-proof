import Nuttall.DeficitICauchyNativeRegularAnalyticSource
import Nuttall.DeficitICauchyActualUpperRegularGraph
import Nuttall.DeficitICauchyActualCentralRegularGraph
import Nuttall.DeficitICauchyActualFixedWindowCentralHeights

/-! The three actual middle sources of one opened lip. All use the
same physical zero graph, the same fixed chart guards and original
increasing physical height. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds

namespace Nuttall.DeficitI

/-- The two physical splices and the true translated middle of one
bank give its three genuine arclength sources. Their closed images
are the exact multipart middle of the stopped physical lip. -/
theorem d8ActualFixedWindow_nativeMiddleSources
    {C E X : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E)
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ} {ρ : ℝ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = p 1) (hB : B.im = -(p 1)) (hDepth : q.V*q.S ≤ p 1)
    (hLower : -(p 1) ≤ (W (-(q.t₀ : ℂ))).im)
    (hUpper : (Z (-(q.t₀ : ℂ))).im ≤ p 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool) :
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X;
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ))) →
    (∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ))) →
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
    let c := fun y => χ y+sideSign right*ρ
    let G := d8LipMiddleAbscissa rL (-rU) gL c gU
    ∃ M : Option Bool → CauchyAnalyticSource,
      (M (some false)).closedSource = (graphPoint gL '' Icc lL rL) ∧
      (M none).closedSource = (graphPoint c '' Icc rL (-rU)) ∧
      (M (some true)).closedSource = (graphPoint gU '' Icc (-rU) (-lU)) ∧
      (∀ j, InjOn (M j).point (M j).support) ∧
      (⋃ j, (M j).closedSource) = graphPoint G '' Icc lL (-lU) := by
  intro χ hχL hχU w yL yU lL aL rL lU aU rU xL xU gL gU c G
  have hM : D8LipMiddleData gL c gU lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ := ρ) DU DL hA hB hDepth χ right
  have hHeight : -(p 1) < rL ∧ rL < -rU ∧ -rU < p 1 :=
    d8ActualFixedWindow_centralHeights (ρ := ρ) DU DL hA hB hDepth hLower hUpper χ right
  have HL := d8ActualReference_regularGraph DL hχL hρ hρ.2 right
  have HU := d8ActualUpper_regularGraph DU hχU hρ hρ.2 right
  obtain ⟨B₁,_,B₂,_,HCenter⟩ := d8ActualCentralTranslate_uniform_regularGraph hE hX
  have HC := HCenter hp hHeight.1 hHeight.2.1.le hHeight.2.2 right ρ
  let SL := HL.nativeAnalyticSource
  let SC := HC.nativeAnalyticSource
  let SU := HU.nativeAnalyticSource
  let M : Option Bool → CauchyAnalyticSource
    | some false => SL
    | none => SC
    | some true => SU
  have hML : (M (some false)).closedSource = graphPoint gL '' Icc lL rL :=
    HL.nativeAnalyticSource_closedSource
  have hMC : (M none).closedSource = graphPoint c '' Icc rL (-rU) :=
    HC.nativeAnalyticSource_closedSource
  have hMU : (M (some true)).closedSource = graphPoint gU '' Icc (-rU) (-lU) :=
    HU.nativeAnalyticSource_closedSource
  refine ⟨M,hML,hMC,hMU,?_,?_⟩
  · intro j
    cases j with
    | none => exact CauchyRegularCurveData.nativeAnalyticSource_injOn_height_graph (g := c) HC
    | some j =>
      cases j
      · exact CauchyRegularCurveData.nativeAnalyticSource_injOn_height_graph (g := gL) HL
      · exact CauchyRegularCurveData.nativeAnalyticSource_injOn_height_graph (g := gU) HU
  · have hUnion : (⋃ j, (M j).closedSource) =
        ((graphPoint gL '' Icc lL rL) ∪ (graphPoint c '' Icc rL (-rU))) ∪
          (graphPoint gU '' Icc (-rU) (-lU)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        cases j with
        | none =>
          rw [hMC] at hj
          exact Or.inl (Or.inr hj)
        | some j =>
          cases j
          · rw [hML] at hj
            exact Or.inl (Or.inl hj)
          · rw [hMU] at hj
            exact Or.inr hj
      · rintro ((hL|hC)|hU)
        · refine mem_iUnion_of_mem (some false) ?_
          rwa [hML]
        · refine mem_iUnion_of_mem none ?_
          rwa [hMC]
        · refine mem_iUnion_of_mem (some true) ?_
          rwa [hMU]
    exact hUnion.trans hM.image_union.symm

end Nuttall.DeficitI
