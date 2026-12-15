import Nuttall.DeficitIIFirstModeStoppedTipHalfPower
import Mathlib.Analysis.Analytic.Polynomial

namespace Nuttall.DeficitII
open Complex Metric Set Filter MeasureTheory Nuttall.DeficitI
open TruncatedDeformation HomogeneousRow CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound
noncomputable section

/-- Bounded physical tangent on the closed actual signed interval.
The two endpoint derivative values are included explicitly. -/
theorem firstMode_closed_tangent_from_signed_szego
    {a b d Xr L η U S B₀ : ℝ} {χ : ℝ → ℝ}
    (HS : SzegoLocalTubeData a b Xr L η B₀ U χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) univ) :
    ∃ M ≥ 1, (∀ y ∈ Icc (-b) b, ‖((deriv χ y : ℝ) : ℂ)+I‖ ≤ M) ∧
      ∀ u v : ℝ, -b ≤ u → u ≤ v → v ≤ b →
        IntervalIntegrable (fun y => ((deriv χ y : ℝ) : ℂ)+I) volume u v := by
  let M₀ := max (max 0 L) (max |deriv χ (-b)| |deriv χ b|)
  let M := M₀+1
  have hM₀ : 0 ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hcap (y : ℝ) (hy : y ∈ Icc (-b) b) : ‖((deriv χ y : ℝ) : ℂ)+I‖ ≤ M := by
    have H : |deriv χ y| ≤ M₀ := by
      rcases lt_or_eq_of_le hy.1 with hL | he
      · rcases lt_or_eq_of_le hy.2 with hR | he
        · exact (HS.graph.graph_deriv_bound y ⟨hL,hR⟩).trans
            ((le_max_right _ _).trans (le_max_left _ _))
        · rw [he]
          exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [← he]
        exact (le_max_left _ _).trans (le_max_right _ _)
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    dsimp [M]
    linarith
  refine ⟨M,hM,hcap,?_⟩
  intro u v hu huv hv
  have hm : Measurable (fun y => ((deriv χ y : ℝ) : ℂ)+I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_deriv (𝕜 := ℝ) (F := ℝ) χ)).add measurable_const
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv (by finiteness)]
  have hConst : IntegrableOn (fun _ : ℝ => M) (Icc u v) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv (by finiteness)).mp intervalIntegrable_const
  have hConst' : Integrable (fun _ : ℝ => M) (volume.restrict (Icc u v)) := hConst
  refine hConst'.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
  exact hcap y ⟨hu.trans hy.1,hy.2.trans hv⟩

/-- At either tip the actual signed stopped row has the required
integrable half-power cap. Unlike the Part I parameterization this
only assumes the signed graph and its local model, allowing a < 0. -/
theorem firstMode_stopped_H_signed_tip_halfPower_of_literal_moments
    (G : D10ActualStoppedContour)
    {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (coef : Fin p → ℂ)
    {a b u h R lam d ε ρ : ℝ} {χ : ℝ → ℝ}
    (hd : 0 < d) (hu : 0 < u) (ell : ℂ) (tip : Bool)
    (hρ : 0 < ρ) (hρb : ρ ≤ b)
    (hTips : ∀ j, (G.E j).chart.tip=cartPoint a (if j then b else -b))
    (hSizes : ∀ j, (G.E j).ρ=ρ)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    {F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (Ch : Chart G.Q (cartPoint a b) (G.F true) F₁ F₂ Z Z₁ σ)
    (hBox : 0 < G.Q.R) {Xr L η U S B₀ : ℝ} (hS : 0 < S) (hL : 0 ≤ L)
    (HS : SzegoLocalTubeData a b Xr L η B₀ U χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) univ)
    (hMom : FirstModeLiteralMomentZero q p a b d ε χ coef) :
    let A := cartPoint a (if tip then b else -b)
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ coef ell
    ∃ r > 0, ∃ K ≥ 0, ∀ w ∈ ball A r, w ∉ range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H w).ofLp j‖ ≤ K*‖w-A‖^(-(1/2):ℝ) := by
  intro A H
  have hInt : Integrable (firstModeSourceDensity q p a b d ε χ coef) := by
    simpa only [pow_zero,one_mul] using (hMom 0 hp).1
  have hb := HS.graph.height_pos
  have hends := And.intro HS.graph.left_end HS.graph.right_end
  obtain ⟨M,hM,hcap,hT⟩ := firstMode_closed_tangent_from_signed_szego HS
  obtain ⟨r,hr,M₂,hM₂⟩ := firstModeY2_bounded_at_actual_signed_tip
    (kernelPolynomial coef) q ε hd tip hb HS.graph.graph_cont hends HS.graph.graph_deriv hM hcap hT hInt
  have hPoly : ContinuousOn (fun z : ℂ => (kernelPolynomial coef).eval z) (closedBall A r) :=
    fun z hz => ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (kernelPolynomial coef))
      z (mem_univ z)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall A r).exists_bound_of_continuousOn hPoly
  apply firstMode_stopped_H_tip_halfPower_of_literal_Y_bounds G hq coef ell tip
    hb hu hρ hρb hTips hSizes hends hEven Ch hBox hS hL HS hr
    (BY₁:=B) (BY₂:=M₂)
  intro w hw hOff
  refine ⟨hB w (ball_subset_closedBall hw),?_⟩
  rw [firstModeY₂_eq_joined_source]
  exact hM₂ w hw hOff

end
end Nuttall.DeficitII
