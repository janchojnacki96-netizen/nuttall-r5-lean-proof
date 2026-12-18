import Nuttall.DeficitIActualStoppedHExteriorAmbientUniformLabels
import Nuttall.DeficitIActualStoppedHEndpointOrdinaryRawBank
import Nuttall.DeficitIActualStoppedHEndpointChartCutoffAnalytic
import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Complete exterior endpoint point case at strict endpoint height:
outside the chart use the proved raw-none cutoff, inside the chart
use exactly the two true native bank contacts and the fixed ordinary
raw row germ. The artificial chart frontier contributes no jump. -/
theorem actual_stopped_H_exterior_strict_endpoint_analyticAt
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : ρ ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hb : 0 < b) (hu : 0 < u)
    (tip : Bool) (Mlip : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (hPad : Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hDisk : ∀ j, (E j).ρ<‖w-(E j).chart.tip‖)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hNative : ∀ right : Bool, w∉(d8StoppedCollarCarrier E false right ∪
        d8StoppedCollarCarrier E true right) ∪ ⋃ i, (Mlip right i).closedSource)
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
    (∀ right : Bool, d8ActualStoppedEndpointChartRegion E Q F tip w →
      (F tip w).arg=endpointSignedLipAngle tip right (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2) →
      w∈(d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
        ⋃ i, (Mlip right i).closedSource) →
    AnalyticAt ℂ (fun z => (H z).ofLp j) w := by
  intro ε d H yL yU g hMid hdEq ha hg hContact
  by_cases hw : d8ActualStoppedEndpointChartRegion E Q F tip w
  · have hK : w∉curvedCut b χ := by
      intro h
      apply hSource
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl h
    have hSlit := actual_endpoint_chart_slit_of_off_curvedCut E Q F tip (C tip) (hAxis tip) hw hK
    let Θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (‖F tip w‖^2)
    have hp : (F tip w).arg≠Θ := by
      intro he
      have hSign : (F tip w).arg=endpointSignedLipAngle tip (!tip)
          (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2) := by
        cases tip <;> simpa [endpointSignedLipAngle,endpointLensUpper,Bool.xor,Θ] using he
      exact hNative (!tip) (hContact (!tip) hw hSign)
    have hm : (F tip w).arg≠ -Θ := by
      intro he
      have hSign : (F tip w).arg=endpointSignedLipAngle tip tip
          (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip w‖^2) := by
        cases tip <;> simpa [endpointSignedLipAngle,endpointLensUpper,Bool.xor,Θ] using he
      exact hNative tip (hContact tip hw hSign)
    have hCF := ((C tip).forward w (by
      rw [mem_closedBall,dist_eq_norm]
      exact hw.1.le)).1.continuousAt
    have hEq := actual_stopped_H_endpoint_eventually_fixed_raw_bank E Q F tip q p a b u h R lam d ε ρ χ c ell
      hDisk hOrder hHeight hw hCF hSlit hp hm
    exact actual_stopped_H_exterior_analyticAt_of_ordinary_fixed_raw_bank E Q F F₁ F₂ Z₁
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c C hρ.1 hSmall hb hu hM hAxis hDisk
      HT HS hχ hEnds hRight hSource hIm ell j hMid hdEq ha hg ⟨_,hEq⟩
  · have hf : Q.R≤‖w-(E tip).chart.tip‖ ∨ Q.S≤‖F tip w‖ := by
      by_cases hR₁ : ‖w-(E tip).chart.tip‖ < Q.R
      · exact Or.inr (le_of_not_gt (fun hS => hw ⟨hR₁,hS⟩))
      · exact Or.inl (le_of_not_gt hR₁)
    exact actual_stopped_H_analyticAt_endpoint_chart_cutoff E Q F F₁ F₂ Z₁ tip
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c (C tip) hρ hSmall hPad hWidth hOrder hf hHeight
      hDisk hb hu HT HS hχ hEnds hRight hSource hIm ell hdEq ha hg j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_strict_endpoint_analyticAt
