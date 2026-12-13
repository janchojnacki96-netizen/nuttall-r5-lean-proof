import Nuttall.DeficitIIFirstModeCauchyAnalytic
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIMellinActualNormalizedRow
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open scoped Matrix Topology BigOperators

noncomputable section

set_option autoImplicit false

private theorem analytic_mat2_mul_B18
    {A B : ℂ → Mat2} {w : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ
      (fun z => A z i j) w)
    (hB : ∀ i j, AnalyticAt ℂ
      (fun z => B z i j) w)
    (i j : Fin 2) :
    AnalyticAt ℂ
      (fun z => (A z*B z) i j) w := by

  simp only [Matrix.mul_apply,Fin.sum_univ_two]

  exact
    ((hA i 0).mul (hB 0 j)).add
      ((hA i 1).mul (hB 1 j))

private theorem analytic_gaugeInv_B18
    {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticAt ℂ f w)
    (h₀ : f w ≠ 0)
    (i j : Fin 2) :
    AnalyticAt ℂ
      (fun z => gaugeInv (f z) i j) w := by

  fin_cases i <;> fin_cases j

  · exact hf
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hf.inv h₀

/-- The actual B11 inverse outer model is
    holomorphic off its own compact cut.

    No positive Mellin target guard.
    No moment determinant assumption. -/
theorem firstModeOuterModelInv_analyticAt_signed
    {a b Xr L η B G d : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d) U V W)
    {w : ℂ}
    (hoff : w ∉ curvedCut b χ)
    (i j : Fin 2) :
    AnalyticAt ℂ
      (fun z =>
        firstModeOuterModelInv a b d χ z i j)
      w := by

  let D := szegoFunction a b χ (deriv χ)
    (firstModeLog d)

  let γ := curvedGamma a b χ

  let dinf :=
    szegoInfinity a b χ (deriv χ)
      (firstModeLog d)

  have hγ :
      AnalyticAt ℂ γ w := by

    have hOpen :
        IsOpen (curvedCut b χ)ᶜ :=
      (curvedCut_closed
        HS.graph.graph_cont).isOpen_compl

    have hDiff :
        DifferentiableOn ℂ γ
          (curvedCut b χ)ᶜ := by

      intro z hz

      exact
        (curvedGamma_global_diff
          HS.graph.height_pos
          HS.graph.graph_cont
          HS.graph.left_end
          HS.graph.right_end
          (fun y hy =>
            (HS.graph.graph_value y hy).1)
          hz).differentiableWithinAt

    exact hDiff.analyticOnNhd hOpen w hoff

  have hD : AnalyticAt ℂ D w :=
    firstModeSzego_analyticOnNhd_signed
      HS w hoff

  have hγ₀ : γ w ≠ 0 :=
    curvedGamma_ne_zero a b χ w

  have hD₀ : D w ≠ 0 :=
    Complex.exp_ne_zero _

  have hDg (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => gaugeInv (D z) i j) w :=
    analytic_gaugeInv_B18 hD hD₀ i j

  have hγg (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z => gaugeInv ((γ z)⁻¹) i j)
        w :=
    analytic_gaugeInv_B18
      (hγ.inv hγ₀) (inv_ne_zero hγ₀) i j

  have hB₀ (i j : Fin 2) :
      AnalyticAt ℂ
        (fun _ : ℂ => outerBasis i j) w :=
    analyticAt_const

  have hB₁ (i j : Fin 2) :
      AnalyticAt ℂ
        (fun _ : ℂ => outerBasisInv i j) w :=
    analyticAt_const

  have hInf (i j : Fin 2) :
      AnalyticAt ℂ
        (fun _ : ℂ => gauge dinf i j) w :=
    analyticAt_const

  have hN₀ (i j : Fin 2) :
      AnalyticAt ℂ
        (fun z =>
          (outerBasis *
            gaugeInv ((γ z)⁻¹) *
              outerBasisInv) i j) w :=
    analytic_mat2_mul_B18
      (analytic_mat2_mul_B18 hB₀ hγg)
      hB₁ i j

  change
    AnalyticAt ℂ
      (fun z =>
        (gaugeInv (D z) *
          (outerBasis *
            gaugeInv ((γ z)⁻¹) *
              outerBasisInv) *
          gauge dinf) i j) w

  exact
    analytic_mat2_mul_B18
      (analytic_mat2_mul_B18 hDg hN₀)
      hInf i j

/-- The actual prefactor is holomorphic
    wherever the B2 factors are analytic. -/
private theorem firstModePrefactor_analyticAt_B18
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : w ∈ Complex.slitPlane) :
    AnalyticAt ℂ (firstModePrefactor d) w := by

  obtain ⟨hrat,hgam⟩ :=
    firstMode_factors_analyticAt hd hw

  have hp :
      AnalyticAt ℂ
        (fun z : ℂ => z^(7/4:ℂ)) w :=
    (analyticAt_id :
      AnalyticAt ℂ (fun z : ℂ => z) w).cpow
        analyticAt_const hw

  unfold firstModePrefactor

  exact (hp.mul hrat).mul hgam

/-- All three actual fixed-label S branches.

    The exterior branch needs NO weight-log
    domain at the target. For a lens branch,
    the B2 logarithm domain guarantees the
    analytic reciprocal of f.

    The coefficient vector is arbitrary. -/
theorem firstMode_fixed_lensRow_analyticAt
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0 < d)
    (hu : 0 < u)
    (c : Fin p → ℂ)
    (ell : ℂ)
    (region : Option Bool)
    (hI : Integrable
      (firstModeSourceDensity
        q p a b d ε χ c))
    {w : ℂ}
    (hoff : w ∉ range
      (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hDomain :
      region = none ∨
        w ∈ firstModeLogDomain d)
    (j : Fin 2) :
    AnalyticAt ℂ
      (fun z =>
        firstModeLensRow region
          q p a b u h R lam d ε χ c ell z j)
      w := by

  have hEnds :
      χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  have hCut : w ∉ curvedCut b χ := by

    intro H
    apply hoff

    rw [physicalMomentPoint_range_eq hEnds]

    exact Or.inl H

  have hG :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h := h) (R := R)
      (lam := lam) (ε := ε)
      HS.graph.height_pos hu
      HS.graph.graph_cont
      HS.graph.left_end
      HS.graph.right_end
      (fun y hy =>
        (HS.graph.graph_value y hy).1)
      hCut hIm

  let E := fun z : ℂ =>
    physicalMellinOuterExponential
      a b u h R lam ε (q:ℝ) χ ell z

  let φ := fun z : ℂ =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let Y₂ := firstModeY₂
    q p a b d ε χ c

  let Y₁ := (kernelPolynomial c).eval

  have hE : AnalyticAt ℂ E w := by

    change AnalyticAt ℂ
      (fun z : ℂ =>
        Complex.exp
          (((q:ℝ):ℂ)*
            (localG u h R lam ε z
              (rootSheet a u z
                (curvedRoot a b χ z))-
              ell/2))) w

    exact
      (analyticAt_const.mul
        (hG.1.sub analyticAt_const)).cexp'

  have hE₀ : E w ≠ 0 :=
    Complex.exp_ne_zero _

  have hY₁ : AnalyticAt ℂ Y₁ w :=
    (AnalyticOnNhd.eval_polynomial
      (𝕜 := ℂ) (kernelPolynomial c))
      w (mem_univ _)

  have hY₂ : AnalyticAt ℂ Y₂ w :=
    firstModeY₂_analyticOnNhd_signed
      c HS.graph.height_pos
      HS.graph.graph_cont hEnds hI
      w hoff

  have hU₁ :
      AnalyticAt ℂ
        (fun z => Y₁ z/E z) w := by

    simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
      hY₁.mul (hE.inv hE₀)

  have hU₂ :
      AnalyticAt ℂ
        (fun z => Y₂ z*E z) w :=
    hY₂.mul hE

  have hα :
      AnalyticAt ℂ
        (fun z =>
          physicalSLensCoefficient region q
            (firstModePrefactor d z) (φ z)) w := by

    cases region with

    | none =>
        exact analyticAt_const

    | some side =>

        have hdom : w ∈ firstModeLogDomain d :=
          hDomain.resolve_left (by simp)

        have hwSlit : w ∈ Complex.slitPlane :=
          hdom.1

        have hf :=
          firstModePrefactor_analyticAt_B18
            hd hwSlit

        have hf₀ :
            firstModePrefactor d w ≠ 0 := by

          rw [←exp_firstModeLog hdom]

          exact Complex.exp_ne_zero _

        have hβ :
            AnalyticAt ℂ
              (fun z =>
                (firstModePrefactor d z)⁻¹ *
                Complex.exp (-((q:ℂ)*φ z))) w :=
          (hf.inv hf₀).mul
            ((analyticAt_const.mul
              hG.2).neg.cexp')

        cases side with

        | false =>
            exact hβ

        | true =>
            simpa only [physicalSLensCoefficient, Pi.neg_apply] using
              (hβ.neg : AnalyticAt ℂ (fun z => -((firstModePrefactor d z)⁻¹ * Complex.exp (-(q * φ z)))) w)

  fin_cases j

  · change
      AnalyticAt ℂ
        (fun z =>
          Y₁ z/E z +
            (Y₂ z*E z)*
              physicalSLensCoefficient region q
                (firstModePrefactor d z) (φ z)) w

    exact hU₁.add (hU₂.mul hα)

  · exact hU₂

/-- Analytic coordinates of the genuine B14
    exterior row at every fixed label. -/
theorem firstModeLipRawRow_analyticAt_signed
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0 < d)
    (hu : 0 < u)
    (c : Fin p → ℂ)
    (ell : ℂ)
    (region : Option Bool)
    (hI : Integrable
      (firstModeSourceDensity
        q p a b d ε χ c))
    {w : ℂ}
    (hoff : w ∉ range
      (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hDomain : region = none ∨
      w ∈ firstModeLogDomain d)
    (j : Fin 2) :
    AnalyticAt ℂ
      (fun z =>
        (firstModeLipRawRow
          q p a b u h R lam d ε χ c ell
          region z).ofLp j) w := by

  have hCut : w ∉ curvedCut b χ := by

    intro H
    apply hoff

    rw [physicalMomentPoint_range_eq
      ⟨HS.graph.left_end,HS.graph.right_end⟩]

    exact Or.inl H

  have hS :=
    firstMode_fixed_lensRow_analyticAt (h := h) (R := R) (lam := lam)
      HS hd hu c ell region hI
      hoff hIm hDomain

  have hN :=
    firstModeOuterModelInv_analyticAt_signed
      HS hCut

  simp only [firstModeLipRawRow,
    WithLp.ofLp_toLp,
    Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_two]

  exact
    ((hS 0).mul (hN 0 j)).add
      ((hS 1).mul (hN 1 j))

end
end Nuttall.DeficitII
