import Nuttall.DeficitIActualStoppedHNativeCircleSortedOrdinaryBanksOfD7
import Nuttall.DeficitIMellinActualSelectedCircleS

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot
open LowerEndpointGraph OuterLog OuterReflection OuterModel
open SzegoInfinity SzegoRegularizedTrace PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open Airy Airy.Saddle LensCommonCollar LensHorizontalOverlap LensEndpointAngles PhysicalPhaseAdapter HomogeneousRow
open scoped ComplexConjugate Topology Matrix
noncomputable section

set_option maxHeartbeats 5000000 in
/-- Install selected regular circle S and shifted P continuity on
the exact physical finite row. Both functions are the original
same-c stopped evaluator's fields, not generic radial traces. -/
theorem actual_stopped_H_native_circle_sorted_ordinary_banks_of_selected_fields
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
    (hLo : y≠(E tip).chart.tip.im-ρ) (hHi : y≠(E tip).chart.tip.im+ρ)
    {DUchart Lchart : ℂ→ℂ} {dloU dhiU dlo dhi : ℝ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) DUchart Q.R Q.S dloU dhiU Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (Dv : PhysicalEndpointInverseCertificate (cartPoint a (sideSign tip*b)) Lchart Q.R Q.S dlo dhi Q.K)
    (Cv : Chart Q (cartPoint a (sideSign tip*b)) (F tip) (F₁ tip) (F₂ tip) Dv.Z Dv.Z₁ (sideSign tip))
    (hTip : ∀ t, (E t).chart.tip=cartPoint a (sideSign t*b))
    (hQU : Q.U=(10/9:ℝ)*dhiU) (hQv : Q.U=(10/9:ℝ)*dhi)
    (hdhiU : 0<dhiU) (hdhiv : 0<dhi) (hCU : 2*dhiU≤Q.C₁) (hCv : 2*dhi≤Q.C₁)
    (hM : 1<MTube) (hρb : ρ<b) (hρR₂ : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hAxisU : ∀ r∈Icc 0 Q.S, DU.Z (-(r:ℂ))∈curvedCut b χ)
    (hAxisv : ∀ r∈Icc 0 Q.S, Dv.Z (-(r:ℂ))∈curvedCut b χ)
    (rU rv : Bool→ℝ)
    (hExitU : ∀ j, rU j∈Icc 0 (Q.C₁*ρ) ∧ ‖DU.Z (lensRay j (rU j))-cartPoint a b‖=ρ)
    (hExitv : ∀ j, rv j∈Icc 0 (Q.C₁*ρ) ∧
      ‖Dv.Z (lensRay j (rv j))-cartPoint a (sideSign tip*b)‖=ρ)
    (hn : 0<n) (hn₁ : 1<n) (τ : ℝ) (hXτ : 0<Real.pi*Real.exp (4*τ))
    (hε : ε=(mellinW n (Real.pi*Real.exp (4*τ)) hn hXτ)⁻¹)
    (hD : d=4*(n:ℝ)*ε) (hRadActual : ρ=1/(Real.log (n:ℝ))^2)
    (hKmax : Kmax=Xr+endpointRMax (9/4-2*Real.log 2))
    (hPhase : PhaseData a b u h R lam ε) :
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
    v∉curvedCut b χ → w∉curvedCut b χ → v∉range (physicalMomentPoint a b χ) →
    (∀ j, w≠DU.Z (lensRay j (rU j))) →
    (∀ j, v≠Dv.Z (lensRay j (rv j))) →
    (F true w).arg≠0 → w≠cartPoint a b+ρ•Complex.I →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane, φ (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    d7CircleUpper T=PU w → T.Pl=OuterReflection.lowerParametrixReflection PU (conj w) →
    ∀ j : Fin 2,
      Tendsto (fun z => (H z).ofLp j) (𝓝[West] v)
        (𝓝 (if useInner then (S v ᵥ* (P v)⁻¹) j else (S v ᵥ* N v) j)) ∧
      Tendsto (fun z => (H z).ofLp j) (𝓝[East] v)
        (𝓝 (if useInner then (S v ᵥ* N v) j else (S v ᵥ* (P v)⁻¹) j)) := by
  intro v w φ PU P S N H West East useInner hOff hOffU hSrc hUEx hvEx hOld hNew hCubic hPU hPL
  have hCirc := actual_stopped_atlas_native_circle_row_sphere E MM RR src tip i hParent X hRow
  have hv : ‖v-(E tip).chart.tip‖=ρ := (hCirc y hy).trans (hρ tip)
  have hvC : ‖v-cartPoint a (sideSign tip*b)‖=ρ := by rwa [←hTip tip]
  have hwC : ‖w-cartPoint a b‖=ρ := by
    cases tip
    · change ‖conj v-cartPoint a b‖=ρ
      have he : conj (cartPoint a b)=cartPoint a (-b) := by
        apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
      have hvC' : ‖v-cartPoint a (-b)‖=ρ := by
        simpa only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] using hvC
      rw [show conj v-cartPoint a b=conj (v-cartPoint a (-b)) by
        rw [map_sub,←he,Complex.conj_conj],Complex.norm_conj]
      exact hvC'
    · simpa only [w,sideSign,if_true,one_mul] using hvC
  have hnQ : 0<(n:ℝ) := by exact_mod_cast hn
  have hPC : ContinuousAt PU w :=
    actualD7UpperCircleValue_continuousAt_regular (q:=(n:ℝ)) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      Q DU CU hQU hdhiU hCU hnQ hd hρ₀ hρR₂ hρS hCutρ hSmall HT HS hM hwC hOffU
      hAxisU rU hExitU hUEx hOld hNew hCubic
  have hSC : ContinuousAt S v := by
    have hε' : (mellinW n (Real.pi*Real.exp (4*τ)) hn hXτ)⁻¹=ε := hε.symm
    have hSC0 := actual_mellin_selected_S_radial_sides
      (σ:=sideSign tip) (u:=u) (h:=h) (R:=R) (lam:=lam) hn hn₁ τ hXτ c ell tip
      (by rfl) Q Dv Cv hQv hdhiv hCv hAxisv rv hvEx
    have hPhase' := hPhase
    rw [hε] at hPhase'
    have hSC1 := hSC0 hPhase'
    simp only [hε',←hD,←hRadActual,←hKmax] at hSC1
    exact (hSC1 HT HS hρb hρR hCutρ hvC hSrc hExitv).2.1
  exact actual_stopped_H_native_circle_sorted_ordinary_banks_of_D7 E Q F F₁ F₂ Z₁ n p a b u h R lam d ε ρ
    χ c ell tip MM RR src i hParent T B hd HT HS C hρ₀ hρ hρR hWidth hLower hUpper hOrder hSeparate hUC
    hCutρ X hy hX hRow hLo hHi hOff hPU hPL hPC hSC

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_native_circle_sorted_ordinary_banks_of_selected_fields
