import Nuttall.DeficitIActualStoppedHExteriorMiddleSeamAnalytic
import Nuttall.DeficitIActualStoppedHOffCarrierPhysicalCases

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open LensHorizontalOverlap HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Actual complete exterior chart dispatch. Strict endpoint heights
use the two native angular contacts; closed middle heights use the
literal middle rail or splice branch. No new scalar row or evaluator. -/
theorem actual_stopped_H_exterior_analytic_off_native
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : ρ ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hb : 0 < b) (hu : 0 < u)
    (Mlip : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (hPad : Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hDisk : ∀ j, (E j).ρ<‖w-(E j).chart.tip‖)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ right, Lip right =
      (d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
        ⋃ i, (Mlip right i).closedSource)
    (hOff : w ∉ ⋃ k, (d8StoppedContourSource E Mlip k).closedSource)
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    (∀ y ∈ Icc yL yU, y∈Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ (tip right : Bool), (if tip then yU < w.im else w.im < yL) →
      (E tip).ρ ≤ ‖w-(E tip).chart.tip‖ → d8ActualStoppedEndpointChartRegion E Q F tip w →
      (F tip w).arg=endpointSignedLipAngle tip right (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2) →
      w∈Lip right) →
    (∀ hy : w.im ∈ Icc yL yU,
      ContinuousAt (g false) w.im ∧ ContinuousAt (g true) w.im ∧ ContinuousAt χ w.im ∧
      (∀ side : Bool, cartPoint (g side w.im) w.im ∈ Lip side) ∧
      ((w.im ∈ Ioo yL yU ∧ (∀ᶠ y in 𝓝 w.im, g false y < χ y ∧ χ y < g true y)) ∨
        (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l<0 ∧ 0<r ∧ g false y=χ y+l ∧ g true y=χ y+r ∧
          ∀ e : ℝ, e≠l → e≠0 → e≠r → let z := shiftedPoint χ y e
            (∀ tip : Bool, (E tip).ρ≤‖z-(E tip).chart.tip‖) →
            H z=d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
              (openedGraphLipRegion (g false) (g true) χ z) z))) →
    AnalyticAt ℂ (fun z => (H z).ofLp j) w := by
  intro ε d H yL yU g hMid hdEq ha hg hContact hMiddle
  have hOff' := hOff
  rw [d8StoppedContour_closedSources_eq E Mlip Lip hLip] at hOff'
  have hBank (right : Bool) : w∉Lip right := by
    intro hw
    exact hOff' (Or.inr (mem_iUnion_of_mem right hw))
  have hN (right : Bool) :
      w∉(d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
          ⋃ i, (Mlip right i).closedSource := by
    rw [←hLip right]
    exact hBank right
  have endpt (tip : Bool) (ht : if tip then yU<w.im else w.im<yL) :
      AnalyticAt ℂ (fun z => (H z).ofLp j) w := by
    apply actual_stopped_H_exterior_strict_endpoint_analyticAt E Q F F₁ F₂ Z₁
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c C hρ hSmall hb hu tip Mlip
      hPad hWidth hOrder ht hM hAxis hDisk HT HS hχ hEnds hRight hN hSource hIm ell j
      hMid hdEq ha hg
    intro right hr ha'
    rw [←hLip right]
    exact hContact tip right ht (hDisk tip).le hr ha'
  by_cases hL : w.im<yL
  · exact endpt false hL
  by_cases hU : yU<w.im
  · exact endpt true hU
  have hy : w.im∈Icc yL yU := ⟨le_of_not_gt hL,le_of_not_gt hU⟩
  obtain ⟨hcL,hcR,hcC,hRail,hLocal⟩ := hMiddle hy
  have hNe (side : Bool) : w.re≠g side w.im := by
    intro he
    apply hBank side
    have hh : cartPoint (g side w.im) w.im=w := by
      apply Complex.ext
      · rw [cartPoint_re,←he]
      · exact cartPoint_im _ _
    exact hh ▸ hRail side
  have hCut : w.re≠χ w.im := by
    intro he
    apply hSource
    rw [physicalMomentPoint_range_eq hEnds]
    apply Or.inl
    exact ⟨(hMid _ hy).1,he⟩
  exact actual_stopped_H_exterior_middle_or_seam_analyticAt E Q F F₁ F₂ Z₁
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c C hρ.1 hSmall hb hu hM hAxis hDisk
    HT HS hχ hEnds hRight hSource hIm ell j hMid hdEq ha hg hcL hcR hcC (hNe false) hCut (hNe true) hLocal

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_analytic_off_native
