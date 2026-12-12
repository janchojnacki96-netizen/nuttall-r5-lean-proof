import Nuttall.DeficitIActualStoppedHExteriorStrictEndpointAnalytic
import Nuttall.DeficitIActualStoppedHMiddleOrdinaryRawBank

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open LensHorizontalOverlap HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Exterior punctured neighbourhoods in the middle region and across
its two physical splice heights. The only seam input is the actual
shifted-offset bank classification, not existence of an analytic germ. -/
theorem actual_stopped_H_exterior_middle_or_seam_analyticAt
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hb : 0 < b) (hu : 0 < u)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hDisk : ∀ j, (E j).ρ<‖w-(E j).chart.tip‖)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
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
    ContinuousAt (g false) w.im → ContinuousAt (g true) w.im → ContinuousAt χ w.im →
    w.re ≠ g false w.im → w.re ≠ χ w.im → w.re ≠ g true w.im →
    (w.im ∈ Ioo yL yU ∧ (∀ᶠ y in 𝓝 w.im, g false y < χ y ∧ χ y < g true y) ∨
      (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l < 0 ∧ 0 < r ∧
        g false y=χ y+l ∧ g true y=χ y+r ∧
        ∀ e : ℝ, e ≠ l → e ≠ 0 → e ≠ r → let z := LensHorizontalOverlap.shiftedPoint χ y e
          (∀ tip : Bool, (E tip).ρ ≤ ‖z-(E tip).chart.tip‖) →
          H z=d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
            (openedGraphLipRegion (g false) (g true) χ z) z)) →
    AnalyticAt ℂ (fun z => (H z).ofLp j) w := by
  intro ε d H yL yU g hMid hdEq ha hg hL hR hC hWL hWC hWR hGeo
  let tag := openedGraphLipRegion (g false) (g true) χ w
  have hEq : ∀ᶠ z in 𝓝 w, H z=d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell tag z := by
    rcases hGeo with ⟨hy,hOrder⟩|hSeam
    · exact actual_stopped_H_middle_eventually_fixed_raw_bank E Q F q p a b u h R lam d ε ρ χ c ell
        hDisk hy hL hR hC hWL hWC hWR hOrder
    · exact actual_stopped_H_seam_eventually_fixed_raw_bank E Q F q p a b u h R lam d ε ρ χ c ell
        hDisk hL hR hC hWL hWC hWR hSeam
  exact actual_stopped_H_exterior_analyticAt_of_ordinary_fixed_raw_bank E Q F F₁ F₂ Z₁
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c C hρ hSmall hb hu hM hAxis hDisk
    HT HS hχ hEnds hRight hSource hIm ell j hMid hdEq ha hg ⟨tag,hEq⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_middle_or_seam_analyticAt
