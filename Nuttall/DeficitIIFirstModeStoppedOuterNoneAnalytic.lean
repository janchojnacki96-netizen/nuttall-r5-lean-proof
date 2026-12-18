import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter
open scoped BigOperators
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

/-- Analyticity of the fixed unopened first-mode row, independently
of the pointwise selector on a pane boundary. -/
theorem firstMode_lipRawRow_none_analyticAt_of_exponential
    {q p : ℕ} {a b u h R lam d ε Xr L η B G : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hE : AnalyticAt ℂ (fun z => physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell z) w)
    (j : Fin 2) :
    AnalyticAt ℂ (fun z =>
      (firstModeLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp j) w := by
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hCut : w ∉ curvedCut b χ := by
    intro hz
    apply hoff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz
  let E := fun z : ℂ => physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell z
  let Y₂ := firstModeY₂ q p a b d ε χ c
  let Y₁ := (kernelPolynomial c).eval
  have hE₀ : E w ≠ 0 := Complex.exp_ne_zero _
  have hY₁ : AnalyticAt ℂ Y₁ w :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (kernelPolynomial c)) w (mem_univ _)
  have hY₂ : AnalyticAt ℂ Y₂ w :=
    firstModeY₂_analyticOnNhd_signed c HS.graph.height_pos HS.graph.graph_cont hEnds hI w hoff
  have hN := firstModeOuterModelInv_analyticAt_signed HS hCut
  have hS (i : Fin 2) : AnalyticAt ℂ
      (fun z => firstModeLensRow none q p a b u h R lam d ε χ c ell z i) w := by
    fin_cases i
    · have hDiv : AnalyticAt ℂ (fun z => Y₁ z/E z) w :=
        (hY₁.div hE hE₀).congr (Filter.Eventually.of_forall fun _ => rfl)
      simpa [firstModeLensRow, firstModeNormalizedRow, physicalSLensCoefficient, E, Y₁, Y₂]
        using hDiv
    · exact hY₂.mul hE
  have hRaw : AnalyticAt ℂ (fun z => (firstModeLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp j) w := by
    simp only [firstModeLipRawRow,WithLp.ofLp_toLp,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two]
    exact ((hS 0).mul (hN 0 j)).add ((hS 1).mul (hN 1 j))
  exact hRaw

/-- For the genuine exterior label, the literal stopped row is analytic
without a target weight-log assumption or a nonreal target guard. The
integer-rank outer exponential is the only new analytic input. -/
theorem firstModeStoppedH_outer_none_analyticAt
    (stop : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d) U V W)
    (c : Fin p → ℂ)
    (ell : ℂ)
    (hI : Integrable
      (firstModeSourceDensity
        q p a b d ε χ c))
    {w : ℂ}
    (hoff : w ∉ range
      (physicalMomentPoint a b χ))
    (hE : AnalyticAt ℂ (fun z => physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell z) w)
    (hDisk : ∀ tip : Bool,
      (stop.E tip).ρ <
        ‖w-(stop.E tip).chart.tip‖)
    (hLabel : ∀ᶠ z : ℂ in 𝓝 w,
      d8ActualStoppedOuterLensLabel
        stop.E stop.Q (ε^8)
        stop.F χ z = none)
    (j : Fin 2) :
    AnalyticAt ℂ
      (fun z =>
        (firstModeStoppedH
          stop q p a b u h R lam d ε
          (ε^8) χ c ell z).ofLp j) w := by

  have hRadius (tip : Bool) :
      ∀ᶠ z : ℂ in 𝓝 w,
        (stop.E tip).ρ <
          ‖z-(stop.E tip).chart.tip‖ := by

    have hC :
        Continuous
          (fun z : ℂ =>
            ‖z-(stop.E tip).chart.tip‖) :=
      by fun_prop

    exact hC.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (hDisk tip))

  have hEq :
      (fun z =>
        (firstModeLipRawRow
          q p a b u h R lam d ε χ c ell
          none z).ofLp j)
        =ᶠ[𝓝 w]
      (fun z =>
        (firstModeStoppedH
          stop q p a b u h R lam d ε
          (ε^8) χ c ell z).ofLp j) := by

    filter_upwards
      [hRadius false,hRadius true,hLabel]
      with z h₀ h₁ htag

    have hOutside (tip : Bool) :
        (stop.E tip).ρ ≤
          ‖z-(stop.E tip).chart.tip‖ := by

      cases tip
      · exact h₀.le
      · exact h₁.le

    rw [firstModeStoppedH_outer
      stop q p a b u h R lam d ε
      (ε^8) χ c ell hOutside,
      htag]

  exact (firstMode_lipRawRow_none_analyticAt_of_exponential HS c ell hI hoff hE j).congr hEq

end
end Nuttall.DeficitII
