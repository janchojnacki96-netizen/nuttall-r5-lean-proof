import Nuttall.DeficitIIFirstModeRealOpenedExteriorAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The unopened literal bank is analytic at the real level off
the original moment source, with the physical degree alignment.
Unlike an opened bank it has no first-mode prefactor or log-domain
condition at the evaluation point. -/
theorem firstMode_lipRawRow_none_analyticAt_real
    {q p : ℕ} {a b u h R lam d ε Xr L η B G : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hCross : 0 < χ 0) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hIm : w.im = 0) (hoff : w ∉ range (physicalMomentPoint a b χ))
    (j : Fin 2) :
    AnalyticAt ℂ (fun z =>
      (firstModeLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp j) w := by
  let E := fun z => physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell z
  let Y₂ := firstModeY₂ q p a b d ε χ c
  let Y₁ := (kernelPolynomial c).eval
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hCut : w ∉ curvedCut b χ := by
    intro hz
    apply hoff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz
  have hE : AnalyticAt ℂ E w :=
    firstMode_outer_exponential_analyticAt_real_off_cut hu hh hCross haPhys hb₂ hDegree
      HS.graph.height_pos HS.graph.graph_cont hEnds
      (fun y hy => (HS.graph.graph_value y hy).1) hIm hCut ell
  have hE₀ : E w ≠ 0 := Complex.exp_ne_zero _
  have hY₁ : AnalyticAt ℂ Y₁ w :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (kernelPolynomial c)) w (mem_univ _)
  have hY₂ : AnalyticAt ℂ Y₂ w :=
    firstModeY₂_analyticOnNhd_signed c HS.graph.height_pos HS.graph.graph_cont hEnds hI w hoff
  have hS (i : Fin 2) : AnalyticAt ℂ
      (fun z => firstModeLensRow none q p a b u h R lam d ε χ c ell z i) w := by
    fin_cases i
    · have hEq : (fun z => firstModeLensRow none q p a b u h R lam d ε χ c ell z 0) =
          fun z => Y₁ z/E z := by
        funext z
        change Y₁ z/E z+(Y₂ z*E z)*0 = Y₁ z/E z
        simp
      change AnalyticAt ℂ (fun z => firstModeLensRow none q p a b u h R lam d ε χ c ell z (0 : Fin 2)) w
      rw [hEq]
      exact hY₁.div hE hE₀
    · change AnalyticAt ℂ (fun z => Y₂ z*E z) w
      exact hY₂.mul hE
  have hN := firstModeOuterModelInv_analyticAt_signed HS hCut
  simp only [firstModeLipRawRow,WithLp.ofLp_toLp,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two]
  exact ((hS 0).mul (hN 0 j)).add ((hS 1).mul (hN 1 j))

end
end Nuttall.DeficitII
