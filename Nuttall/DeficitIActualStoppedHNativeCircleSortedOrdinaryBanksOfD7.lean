import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Nuttall.DeficitIAiryActualCircleHRadialTrace
import Nuttall.DeficitIMellinActualOuterInverseContinuity

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot
open LowerEndpointGraph OuterLog OuterReflection OuterModel
open SzegoInfinity SzegoRegularizedTrace PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open Airy Airy.Saddle LensCommonCollar LensHorizontalOverlap
open scoped ComplexConjugate Topology Matrix
noncomputable section

set_option maxHeartbeats 3500000 in
/-- Full ordinary face banks for the true selected native circle
row. Use the genuine D7 point value record only to identify the
invertible actual P; no ordinary limit is upgraded from a radial
path. Both face filters come from the same ordered native row. -/
theorem actual_stopped_H_native_circle_sorted_ordinary_banks_of_D7
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (tip : Bool)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (src : D8StoppedArcIndex E MM RR) (i : Fin 24)
    (hParent : src.1=Sum.inl (tip,Sum.inl i))
    {κ c₀ Kbudget Wbudget M MTube Xr δ Kmax L : ℝ}
    (T : D7CircleTrace (n:ℝ) ρ κ ε c₀ Kbudget Wbudget M)
    (B : D7CircleBudget (n:ℝ) ρ κ ε c₀ Kbudget Wbudget M)
    (hd : 0<d)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (MTube*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hρ₀ : 0 < ρ) (hρ : ∀ i, (E i).ρ = ρ) (hρR : ρ < Q.R)
    (hWidth : ρ < d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hSeparate : 2*ρ < ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hUC : Q.U < Q.C₁) (hCutρ : Q.C₁*ρ ≤ Q.S)
    (X : ℝ→ℝ) {lo hi y : ℝ} (hy : y∈Ioo lo hi) (hX : ContinuousAt X y)
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR) src).closedSource)
    (hLo : y≠(E tip).chart.tip.im-ρ) (hHi : y≠(E tip).chart.tip.im+ρ) :
    let v := cartPoint (X y) y
    let w := if tip then v else conj v
    let φ := fun w : ℂ => LowerEndpointGraph.phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := if tip then PU else OuterReflection.lowerParametrixReflection PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let N := physicalMellinOuterModelInv a b d χ
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let West := {z : ℂ | z.re < X z.im}
    let East := {z : ℂ | X z.im < z.re}
    let useInner := (E tip).chart.tip.re < v.re
    v∉curvedCut b χ →
    d7CircleUpper T=PU w →
    T.Pl=OuterReflection.lowerParametrixReflection PU (conj w) →
    ContinuousAt PU w → ContinuousAt S v →
    ∀ j : Fin 2,
      Tendsto (fun z => (H z).ofLp j) (𝓝[West] v)
        (𝓝 (if useInner then (S v ᵥ* (P v)⁻¹) j else (S v ᵥ* N v) j)) ∧
      Tendsto (fun z => (H z).ofLp j) (𝓝[East] v)
        (𝓝 (if useInner then (S v ᵥ* N v) j else (S v ᵥ* (P v)⁻¹) j)) := by
  intro v w φ PU P S N H West East useInner hOff hPU hPL hPC hSC
  have hCirc := actual_stopped_atlas_native_circle_row_sphere E MM RR src tip i hParent X hRow
  have hv : ‖v-(E tip).chart.tip‖=ρ := (hCirc y hy).trans (hρ tip)
  have hNear : ∀ᶠ t : ℝ in 𝓝 v.im, ‖cartPoint (X t) t-(E tip).chart.tip‖=ρ := by
    have hvY : v.im=y := cartPoint_im _ _
    rw [hvY]
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
    exact (hCirc t ht).trans (hρ tip)
  have hP : ContinuousAt (fun z => (P z)⁻¹) v := by
    cases tip
    · have h := (actualD7LowerCircleValue_continuousAt_of_upper T B hPL hPC).2
      simpa only [P,w,Bool.false_eq_true,if_false,Complex.conj_conj,PU] using h
    · have h := actualD7UpperCircleValue_inverse_continuousAt_of_D7 T B hPU hPC
      simpa only [P,w,if_true,PU] using h
  have hN : ContinuousAt N v :=
    (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ₀.le HT HS hOff).1
  exact actual_stopped_H_circle_full_ordinary_sorted_face_banks E Q F F₁ F₂ Z₁ n p a b u h R lam d ε ρ
    χ c ell tip C hρ₀ hρ hρR hWidth hLower hUpper hOrder hSeparate hUC hCutρ hv X
    (by simpa only [v,cartPoint_im] using hX) (by simp [v,cartPoint_re,cartPoint_im])
    (by simpa only [v,cartPoint_im] using hLo) (by simpa only [v,cartPoint_im] using hHi)
    hNear hSC hP hN

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_native_circle_sorted_ordinary_banks_of_D7
