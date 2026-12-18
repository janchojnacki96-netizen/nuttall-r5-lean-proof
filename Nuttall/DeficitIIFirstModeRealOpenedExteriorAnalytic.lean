import Nuttall.DeficitIIFirstModeRealLensCoefficientAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2400000 in
/-- Each of the two literal opened exterior rows is analytic through
the real level off its original source, on the first-mode log domain.
This is the actual row, not a row with an independent sheet choice. -/
theorem firstMode_lipRawRow_open_analyticAt_real
    {q p : ℕ} {a b u h R lam d ε Xr L η B G : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hIm : w.im = 0) (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hPos : 0 < w.re) (hDom : w ∈ firstModeLogDomain d)
    (side : Bool) (j : Fin 2) :
    AnalyticAt ℂ (fun z =>
      (firstModeLipRawRow q p a b u h R lam d ε χ c ell (some side) z).ofLp j) w := by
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
  let α := fun z => physicalSLensCoefficient (some side) q (firstModePrefactor d z)
    (phaseWithRoot a u h R lam ε z (curvedRoot a b χ z))
  have hα : AnalyticAt ℂ α w :=
    firstMode_lens_coefficient_analyticAt_real hu hh hd haPhys hb₂ hDegree HS hIm hCut
      hPos hDom ell (some side)
  have hS (i : Fin 2) : AnalyticAt ℂ
      (fun z => firstModeLensRow (some side) q p a b u h R lam d ε χ c ell z i) w := by
    fin_cases i
    · change AnalyticAt ℂ (fun z => Y₁ z/E z+(Y₂ z*E z)*α z) w
      exact (hY₁.div hE hE₀).add ((hY₂.mul hE).mul hα)
    · exact hY₂.mul hE
  have hN := firstModeOuterModelInv_analyticAt_signed HS hCut
  simp only [firstModeLipRawRow,WithLp.ofLp_toLp,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two]
  exact ((hS 0).mul (hN 0 j)).add ((hS 1).mul (hN 1 j))

/-- At a strict point of an opened pane, the same stopped row inherits
the real-axis continuation of its selected raw row. -/
theorem firstMode_stopped_H_open_analyticAt_real
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B G : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hIm : w.im = 0) (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hPos : 0 < w.re) (hDom : w ∈ firstModeLogDomain d)
    (side : Bool)
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hLabel : ∀ᶠ z : ℂ in 𝓝 w, d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ z = some side)
    (j : Fin 2) :
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  have hA := firstMode_lipRawRow_open_analyticAt_real (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    hu hh hd hCross haPhys hb₂ hDegree HS c ell hI hIm hoff hPos hDom side j
  apply hA.congr
  have hD (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (stop.E t).ρ < ‖z-(stop.E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk t))
  filter_upwards [hD false,hD true,hLabel] with z h0 h1 hl
  have hDz (t : Bool) : (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖ := by
    cases t
    · exact h0.le
    · exact h1.le
  rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hDz,hl]

end
end Nuttall.DeficitII
