import Nuttall.DeficitICauchyActualMiddleIndexedDispatch

/-! The middle dispatcher with the actual two physical chart
witnesses and exact stopped-lip labels. Lateral gap and region
order are those of the same fixed-width native middle, not a
separately chosen rectangle. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation Nuttall.DeficitI.LensGlobalBlend
noncomputable section
namespace Nuttall.DeficitI

set_option maxHeartbeats 1500000 in
theorem d8ActualMiddleNative_allBlocks
    {q : Scales} {O P : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    (DU : Chart q O FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q P FL FL₁ FL₂ W W₁ (-1))
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R₀ VC : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R₀)
    (stopL stopU : Bool → ℝ)
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun bank => d8ActualOldHorizontalBank q W false bank ρ
    let xU := fun bank u => d8ActualOldHorizontalBank q Z true bank ρ (-u)
    let gL := fun bank => joinedPhysical lL rL aL w ρ bank χ (xL bank)
    let gU := fun bank y => joinedPhysical lU rU aU w ρ bank (fun u => χ (-u)) (xU bank) (-y)
    let gC := fun bank y => χ y+sideSign bank*ρ
    let BV := (q.U/q.m+(2/w)*((1+max (q.c₁/q.m) 1)*R₀))+1
    let V : Option Bool → ℝ := fun j => if j = none then VC else BV
    let c := 2*min (q.c₁/q.M) 1
    (∀ bank, D8StoppedLipLabelCarriers (M bank) W Z ρ q.c₁ q.C₁ (stopL bank) (stopU bank)
      (endpointLensUpper false bank) (endpointLensUpper true bank) (gL bank) (gC bank) (gU bank)
      lL rL (-rU) (-lU)) →
    rL ≤ -rU →
    (∀ bank,
      CauchyPhysicalGraphHeightBudget (R bank (.inr (some false))).parentPoint (gL bank)
        (R bank (.inr (some false))).parentLength lL rL BV ∧
      CauchyPhysicalGraphHeightBudget (R bank (.inr (some true))).parentPoint (gU bank)
        (R bank (.inr (some true))).parentLength (-rU) (-lU) BV ∧
      CauchyPhysicalGraphHeightBudget (R bank (.inr none)).parentPoint (gC bank)
        (R bank (.inr none)).parentLength rL (-rU) VC) →
    (∀ (bank : Bool) (j : Option Bool), (R bank (.inr j)).length ≤ ρ) →
    ∀ (i j : D8MiddleNativeIndex R), i ≠ j →
    ∀ {σ τ : ℂ}, ‖σ‖ = 1 → ‖τ‖ = 1 →
    let A := d8MiddleNativeSource R
    ∃ T U : CauchyArcOp, ‖T‖ ≤ d8MiddleOperatorCap V c ∧ ‖U‖ ≤ d8MiddleOperatorCap V c ∧
      CauchyEndpointBlockRep (A i).support (A j).support (A i).point (A j).point (A j).tangent σ T ∧
      CauchyEndpointBlockRep (A j).support (A i).support (A j).point (A i).point (A i).tangent τ U := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU gC BV V c hLabels hOrder hBudgets hLength
    i j hij σ τ hσ hτ A
  have hWell := d8ActualSplices_sameHeight_lateralGap DU DL hχL hχU hρ hR
  have hc : 0 < c := hWell.1
  have hγ (bank : Bool) (k : Option Bool) :
      CauchyPhysicalGraphHeightBudget (R bank (.inr k)).parentPoint
        (d8MiddleGraphFn (gL bank) (gC bank) (gU bank) k)
        (R bank (.inr k)).parentLength (d8MiddleLower lL rL (-rU) k)
        (d8MiddleUpper rL (-rU) (-lU) k) (V k) := by
    rcases k with _|(_|_)
    · exact (hBudgets bank).2.2
    · exact (hBudgets bank).1
    · exact (hBudgets bank).2.1
  have hLat (k : Option Bool) (y : ℝ)
      (hy : y ∈ Icc (d8MiddleLower lL rL (-rU) k) (d8MiddleUpper rL (-rU) (-lU) k)) :
      c*ρ ≤ ‖graphPoint (d8MiddleGraphFn (gL true) (gC true) (gU true) k) y -
        graphPoint (d8MiddleGraphFn (gL false) (gC false) (gU false) k) y‖ := by
    rcases k with _|(_|_)
    · have hC : c ≤ 2 := by
        have hM : min (q.c₁/q.M) 1 ≤ 1 := min_le_right _ _
        dsimp only [c]
        linarith only [hM]
      have hC' := mul_le_mul_of_nonneg_right hC hρ.1.le
      refine hC'.trans ?_
      simpa [d8MiddleGraphFn,gC,sideSign,sub_eq_add_neg] using
        d8ActualCentralTranslate_sameHeight_gap χ (y := y) hρ.1.le
    · exact hWell.2.1 y hy
    · exact hWell.2.2 y hy
  exact d8MiddleNative_allBlocks_of_actualHeights R gL gC gU V hρ.1 hc hOrder hγ hLength
    hLat i j hij hσ hτ

end Nuttall.DeficitI
