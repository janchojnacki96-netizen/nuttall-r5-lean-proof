import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyFixedWindowMiddleCarrier

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
  LensGlobalBlend TruncatedDeformation
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2000000 in
/-- Convert the retained same-native-refinement geometry to the
exact stopped selector's middle and seam fields. No chart, stop,
native parent, or cell is reselected. The signed analytic W fields
and the quantitative jump inputs are not asserted here. -/
theorem d8ActualStopped_W_geometry_of_sameNativeBudgets
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z Z₁ : Bool→ℂ→ℂ)
    (CU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true) (Z true) (Z₁ true) 1)
    (CL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false) (Z false) (Z₁ false) (-1))
    (hZ : ∀ t, (E t).chart.Z=Z t)
    {b ρ : ℝ} {χ : ℝ→ℝ}
    (hA : (E true).chart.tip.im=b) (hB : (E false).chart.tip.im= -b)
    (hDepth : Q.V*Q.S≤b)
    (N : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement N)
    (stopL stopU : Bool→ℝ) (Vm : Option Bool→ℝ) :
    let w := d8AxisFixedWidth Q
    let yL (Zc : Bool→ℂ→ℂ) := (Zc false (-(Q.t₀:ℂ))).im
    let yU (Zc : Bool→ℂ→ℂ) := ((d8ConjugateChartFn (Zc true)) (-(Q.t₀:ℂ))).im
    let lL (Zc : Bool→ℂ→ℂ) := yL Zc+w
    let rL (Zc : Bool→ℂ→ℂ) := yL Zc+4*w
    let lU (Zc : Bool→ℂ→ℂ) := yU Zc+w
    let rU (Zc : Bool→ℂ→ℂ) := yU Zc+4*w
    let gL (Zc : Bool→ℂ→ℂ) (right : Bool) := joinedPhysical (lL Zc) (rL Zc)
      (yL Zc+2*w) w ρ right χ (d8ActualOldHorizontalBank Q (Zc false) false right ρ)
    let gU (Zc : Bool→ℂ→ℂ) (right : Bool) := fun y => joinedPhysical (lU Zc) (rU Zc)
      (yU Zc+2*w) w ρ right (fun t => χ (-t))
      (fun t => d8ActualOldHorizontalBank Q (Zc true) true right ρ (-t)) (-y)
    let gC (right : Bool) := fun y => χ y+sideSign right*ρ
    let g (Zc : Bool→ℂ→ℂ) (right : Bool) (j : Option Bool) : ℝ→ℝ := match j with
      | some false => gL Zc right
      | none => gC right
      | some true => gU Zc right
    let lo (Zc : Bool→ℂ→ℂ) (j : Option Bool) : ℝ := match j with
      | some false => lL Zc
      | none => rL Zc
      | some true => -rU Zc
    let hi (Zc : Bool→ℂ→ℂ) (j : Option Bool) : ℝ := match j with
      | some false => rL Zc
      | none => -rU Zc
      | some true => -lU Zc
    let Ze := fun t => (E t).chart.Z
    let loSeam := d8ActualStoppedLensSeam E Q false
    let hiSeam := d8ActualStoppedLensSeam E Q true
    let stop := fun tip => if tip then stopU else stopL
    (∀ right, D8StoppedLipLabelCarriers (N right) (Z false) (Z true) ρ Q.c₁ Q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL Z right) (gC right) (gU Z right) (lL Z) (rL Z) (-rU Z) (-lU Z)) →
    (∀ right,
      Z false (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper false right) (stopL right)) =
        graphPoint (gL Z right) (lL Z) ∧
      Z true (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper true right) (stopU right)) =
        graphPoint (gU Z right) (-lU Z)) →
    (∀ right j, CauchyPhysicalGraphHeightBudget (R right (.inr j)).parentPoint
      (g Z right j) (R right (.inr j)).parentLength (lo Z j) (hi Z j) (Vm j)) →
    (∀ right, D8LipMiddleData (g Ze right (some false)) (g Ze right none) (g Ze right (some true))
      loSeam (rL Ze) (-rU Ze) hiSeam) ∧
    (∀ right, D8StoppedLipLabelCarriers (N right) (Z false) (Z true) ρ Q.c₁ Q.C₁
      (stop false right) (stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
      (g Ze right (some false)) (g Ze right none) (g Ze right (some true)) loSeam (rL Ze) (-rU Ze) hiSeam) ∧
    (∀ right j, CauchyPhysicalGraphHeightBudget (R right (.inr j)).parentPoint
      (g Ze right j) (R right (.inr j)).parentLength (lo Ze j) (hi Ze j) (Vm j)) ∧
    (∀ tip right, ((E tip).chart.Z
      (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
      d8ActualStoppedLensSeam E Q tip) ∧ loSeam≤hiSeam := by
  intro w yL yU lL rL lU rU gL gU gC g lo hi Ze loSeam hiSeam stop hLabels hSeams hHeight
  have hZe : Ze=Z := funext hZ
  have hLo : loSeam=lL Z := by
    simp only [loSeam,d8ActualStoppedLensSeam,Bool.false_eq_true,if_false,lL,yL,w,hZ false]
  have hHi : hiSeam= -lU Z := by
    simp only [hiSeam,d8ActualStoppedLensSeam,if_true,lU,yU,w,hZ true,neg_add,sub_eq_add_neg]
  have hJ (right : Bool) : D8LipMiddleData (g Ze right (some false)) (g Ze right none)
      (g Ze right (some true)) loSeam (rL Ze) (-rU Ze) hiSeam := by
    rw [hLo,hHi,hZe]
    exact d8ActualFixedWindow_middleData (ρ:=ρ) CU CL hA hB hDepth χ right
  have hOrd : loSeam≤hiSeam :=
    (hJ false).lower_order.trans ((hJ false).middle_order.le.trans (hJ false).upper_order)
  refine ⟨hJ,?_,?_,?_,hOrd⟩
  · intro right
    rw [hLo,hHi,hZe]
    exact hLabels right
  · intro right j
    rw [hZe]
    exact hHeight right j
  · intro tip right
    cases tip
    · change ((E false).chart.Z
        (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper false right) (stopL right))).im = loSeam
      rw [hZ false,(hSeams right).1, hLo]
      simp [graphPoint,Complex.mul_im]
    · change ((E true).chart.Z
        (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper true right) (stopU right))).im = hiSeam
      rw [hZ true,(hSeams right).2, hHi]
      simp [graphPoint,Complex.mul_im]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStopped_W_geometry_of_sameNativeBudgets
