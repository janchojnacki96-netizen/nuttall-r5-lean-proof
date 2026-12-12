import Nuttall.DeficitICauchyActualStoppedHMiddleNormal
import Nuttall.DeficitICauchyActualStoppedMiddleNormalGeometry
import Nuttall.DeficitICauchyActualNativeOuterLipJump
import Nuttall.DeficitID8RowNorm

/-! The finite native middle bank has the exact H± sequence and
literal physical jump on the same existing W. This projection
does not choose the common κ (the true exterior rays do), does
not create a physical chart, and does not assert representation. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar LensHorizontalOverlap LensGlobalBlend LensPhysicalOrientation
open scoped Topology

set_option autoImplicit false

set_option maxHeartbeats 2800000 in
theorem d8ActualStoppedH_middle_native_sequence_and_jump
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (W : D8StoppedArcRefinement N) (V : Bool → Option Bool → ℝ)
    (CL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false) (E false).chart.Z (Z₁ false) (-1))
    (CU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true) (E true).chart.Z (Z₁ true) 1)
    (hCL : (E false).chart.tip.im= -b) (hCU : (E true).chart.tip.im=b)
    (hDepth : Q.V*Q.S≤b) (hρ : ρ∈Ioc 0 Q.ρmax)
    (hρE : ∀ tip, (E tip).ρ=ρ) (hWidth : ρ<d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im)
    (hAxis : ∀ tip, ∀ r∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im=(E tip).chart.Z (-(r:ℂ)))
    (hχ : ∀ y∈Ioo (-b) b, DifferentiableAt ℝ χ y)
    (κ : ℕ→ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let w := d8AxisFixedWidth Q
    let ZL := (E false).chart.Z
    let ZU := (E true).chart.Z
    let yL := (ZL (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn ZU) (-(Q.t₀:ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let lower := fun right => joinedPhysical lL rL aL w ρ right χ
      (d8ActualOldHorizontalBank Q ZL false right ρ)
    let middle := fun right y => χ y+sideSign right*ρ
    let upper := fun right y => joinedPhysical lU rU aU w ρ right (fun y => χ (-y))
      (fun y => d8ActualOldHorizontalBank Q ZU true right ρ (-y)) (-y)
    let lo (j : Option Bool) : ℝ := match j with
      | some false => lL
      | none => rL
      | some true => -rU
    let hi (j : Option Bool) : ℝ := match j with
      | some false => rL
      | none => -rU
      | some true => -lU
    let g (right : Bool) (j : Option Bool) : ℝ→ℝ := match j with
      | some false => lower right
      | none => middle right
      | some true => upper right
    let raw := d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N W)
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    (∀ right j, let W' := W right (.inr j)
      CauchyPhysicalGraphHeightBudget W'.parentPoint (g right j) W'.parentLength
        (lo j) (hi j) (V right j)) →
    (∀ right j, ∀ z∈(N right (.inr j)).closedSource, ∀ r : Option Bool, ContinuousAt (raw r) z) →
    ∀ (right : Bool) (j : Option Bool)
      (k : Fin (d8StoppedArcParents E N W (.inr (right,.inr j))).count),
      let A' := A ⟨.inr (right,.inr j),k⟩
      let plus (s : ℝ) := raw (if right then some false else none) (A'.point s)
      let minus (s : ℝ) := raw (if right then none else some true) (A'.point s)
      let Δ (s : ℝ) := d8ActualMellinLipDelta n a b u h R lam d ε χ (A'.point s)
      (∀ i : Fin 2, ∀ᵐ s ∂volume.restrict A'.support,
        Tendsto (fun m => (H (A'.point s+((κ m:ℝ):ℂ)*Complex.I*A'.tangent s)).ofLp i)
          atTop (𝓝 ((plus s).ofLp i))) ∧
      (∀ i : Fin 2, ∀ᵐ s ∂volume.restrict A'.support,
        Tendsto (fun m => (H (A'.point s+((-(κ m):ℝ):ℂ)*Complex.I*A'.tangent s)).ofLp i)
          atTop (𝓝 ((minus s).ofLp i))) ∧
      (∀ s, plus s=d8RowMul (minus s) (1+Δ s)) := by
  intro w ZL ZU yL yU lL aL rL lU aU rU lower middle upper lo hi g raw A H
    hHeight hRaw right j k A' plus minus Δ
  have hG := d8ActualStoppedMiddle_native_normal_geometry E Q F F₁ F₂ Z₁ b ρ χ CL CU
    hCL hCU hDepth hρ hLower hUpper hAxis hχ j
  obtain ⟨hOrd,hLo,hHi,hEq,hDiff,hCont⟩ := hG
  have hNormal := d8ActualStoppedH_native_middle_both_normal E Q F n p a b u h R lam d ε ρ χ c ell
    N W right j (g right j) (lo j) (hi j) (V right j) hρE hWidth hLower hUpper hOrd
      hLo hHi (hHeight right j) (hEq right) (hDiff right) hCont (hRaw right j) k
  let J : D8Row →L[ℂ] (Fin 2 → ℂ) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).toContinuousLinearMap
  have hEval (i : Fin 2) : Continuous (fun v : D8Row => v.ofLp i) :=
    (continuous_apply i).comp J.continuous
  refine ⟨?_,?_,?_⟩
  · intro i
    filter_upwards [hNormal] with s hs
    have hT := (hEval i).continuousAt.tendsto.comp ((hs 1 (Or.inl rfl)).comp hκ)
    simpa only [Function.comp_def,one_mul,if_pos rfl,ite_true] using hT
  · intro i
    filter_upwards [hNormal] with s hs
    have hT := (hEval i).continuousAt.tendsto.comp ((hs (-1) (Or.inr rfl)).comp hκ)
    have hN : (-1:ℝ)≠1 := by norm_num
    simpa only [Function.comp_def,neg_one_mul,if_neg hN] using hT
  · intro s
    have hJ := d8ActualMellinLipRawRows_jump n p a b u h R lam d ε χ c ell (A'.point s) (!right)
    cases right <;> simpa [plus,minus,Δ] using hJ

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_middle_native_sequence_and_jump
