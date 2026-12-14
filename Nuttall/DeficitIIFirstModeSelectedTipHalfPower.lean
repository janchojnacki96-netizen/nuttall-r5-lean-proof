import Nuttall.DeficitIIFirstModeStoppedTipHalfPower
import Mathlib.Analysis.Analytic.Polynomial

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Metric Set MeasureTheory TruncatedDeformation LensCommonCollar CurvedRoot
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds HomogeneousRow
open PhysicalCutClearance SzegoLocalTubeBound
noncomputable section

set_option maxHeartbeats 3200000 in
/-- The selected D5 source itself supplies both local Y caps of B104.
The zeroth homogeneous moment supplies absolute integrability, and
the upper Airy chart and signed Szegő tube are unchanged. -/
theorem firstMode_stopped_H_tip_halfPower_of_literal_moments
    (G : D10ActualStoppedContour)
    {C E X : ℝ} (hE : 0≤E) (hX : RightAnchor C E X)
    {v : PhaseParameterVector} (hv : v∈saddleParamDomain C E)
    {q p : ℕ} (hq : 0<q) (hp : 0<p) (coef : Fin p→ℂ)
    {d ε ρ : ℝ} (hd : 0<d) (ha : 0<v 0) (ell : ℂ) (tip : Bool)
    (hρ : 0<ρ) (hρb : ρ≤v 1)
    (hTips : ∀ j, (G.E j).chart.tip=cartPoint (v 0) (if j then v 1 else -(v 1)))
    (hSizes : ∀ j, (G.E j).ρ=ρ)
    {F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (Ch : LensCommonCollar.Chart G.Q (cartPoint (v 0) (v 1)) (G.F true) F₁ F₂ Z Z₁ σ)
    (hBox : 0<G.Q.R) {Xr L η U S B₀ : ℝ} (hS : 0<S) (hL : 0≤L) :
    let a := v 0
    let b := v 1
    let u := v 2
    let h := v 3
    let R := v 4
    let lam := v 5
    let χ := closedZeroCoordinate a b u h R lam (v 6) X
    let A := cartPoint a (if tip then b else -b)
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ coef ell
    0<u →
    (∀ y∈Ioo (-b) b, χ (-y)=χ y) →
    SzegoLocalTubeData a b Xr L η B₀ U χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) univ →
    FirstModeLiteralMomentZero q p a b d ε χ coef →
    ∃ r>0, ∃ K≥0, ∀ w∈ball A r, w∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H w).ofLp j‖ ≤ K*‖w-A‖^(-(1/2):ℝ) := by
  intro a b u h R lam χ A H hu hEven HS hMom
  have hInt : Integrable (firstModeSourceDensity q p a b d ε χ coef) := by
    simpa only [pow_zero,one_mul] using (hMom 0 hp).1
  obtain ⟨hb,_,hends,_,_,_,_,_⟩ := physicalY2_closedZero_tangent_bounds hE hX hv
  obtain ⟨r,hr,M,hM⟩ := firstModeY2_closedZero_bounded_at_tip hE hX hv
    (kernelPolynomial coef) q ε hd ha tip hInt
  have hPoly : ContinuousOn (fun z : ℂ => (kernelPolynomial coef).eval z) (closedBall A r) :=
    fun z hz => ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (kernelPolynomial coef))
      z (mem_univ z)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall A r).exists_bound_of_continuousOn hPoly
  apply firstMode_stopped_H_tip_halfPower_of_literal_Y_bounds G hq coef ell tip
    hb hu hρ hρb hTips hSizes hends hEven Ch hBox hS hL HS hr
    (BY₁:=B) (BY₂:=M)
  intro w hw hOff
  refine ⟨hB w (ball_subset_closedBall hw),?_⟩
  rw [firstModeY₂_eq_joined_source]
  exact hM w hw hOff

end
end Nuttall.DeficitII
