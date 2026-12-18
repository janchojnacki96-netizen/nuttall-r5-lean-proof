import Nuttall.DeficitIISaddleJointMultiplier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology Interval

noncomputable section

set_option maxHeartbeats 800000

variable {P : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Preserve parameters and contract only
the last complex coordinate. -/
private def jointScale (k : ℕ) (s : ℝ) :
    (P × ℂ) →L[ℂ] (P × ℂ) :=

  (ContinuousLinearMap.fst ℂ P ℂ).prod
    (((s : ℂ) ^ k) •
      ContinuousLinearMap.snd ℂ P ℂ)

private theorem jointScale_apply
    (k : ℕ) (s : ℝ) (x : P × ℂ) :
    jointScale k s x =
      (x.1, (s : ℂ) ^ k * x.2) := by
  simp [jointScale, smul_eq_mul]

private theorem jointScale_continuous (k : ℕ) :
    Continuous (jointScale (P := P) k) := by

  let E :=
    (ContinuousLinearMap.prodL ℂ :
      (((P × ℂ) →L[ℂ] P) ×
        ((P × ℂ) →L[ℂ] ℂ)) ≃L[ℂ]
          ((P × ℂ) →L[ℂ] (P × ℂ)))

  have hh :
      Continuous (fun s : ℝ =>
        (ContinuousLinearMap.fst ℂ P ℂ,
          ((s : ℂ) ^ k) •
            ContinuousLinearMap.snd ℂ P ℂ)) := by
    fun_prop

  exact E.continuous.comp hh

private theorem jointScale_norm
    (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖jointScale (P := P) k s‖ ≤ 1 := by

  have hsn : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact hs.2

  apply ContinuousLinearMap.opNorm_le_bound _
    zero_le_one

  intro x

  rw [jointScale_apply, Prod.norm_def, one_mul]

  apply max_le

  · exact norm_fst_le x

  · rw [Complex.norm_mul, Complex.norm_pow]

    exact
      (mul_le_of_le_one_left
        (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hsn)).trans (norm_snd_le x)

/-- Common analytic weighted radial transform,
with fixed integer powers k and m. -/
theorem jointRadial_analytic
    (F : P × ℂ → ℂ) (p0 : P)
    (k m : ℕ)
    (hF : AnalyticAt ℂ F (p0, 0)) :
    AnalyticAt ℂ
      (fun x : P × ℂ =>
        ∫ s in (0 : ℝ)..1,
          (s : ℂ) ^ m *
            F (x.1, (s : ℂ) ^ k * x.2))
      (p0, 0) := by

  have hω :
      Continuous (fun s : ℝ => (s : ℂ) ^ m) := by
    fun_prop

  have hωn (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(s : ℂ) ^ m‖ ≤ 1 := by

    rw [Complex.norm_pow,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]

    exact pow_le_one₀ hs.1 hs.2

  have hh :=
    analyticAt_interval_linear_average
      F (p0, 0) (p0, 0)
      (jointScale (P := P) k)
      (fun s => (s : ℂ) ^ m)
      hF
      (jointScale_continuous (P := P) k).continuousOn
      hω.continuousOn
      (fun _ hs => jointScale_norm k hs)
      hωn

  apply hh.congr

  filter_upwards with x

  apply intervalIntegral.integral_congr

  intro s hs

  dsimp only
  rw [jointScale_apply, smul_eq_mul]

  have heq :
      (p0, (0 : ℂ)) +
        (x.1 - p0, (s : ℂ) ^ k * x.2) =
          (x.1, (s : ℂ) ^ k * x.2) := by

    ext <;> simp [add_sub_cancel]

  simpa [Prod.sub_def] using
    congrArg (fun y => (s : ℂ) ^ m * F y) heq

/-- Literal radialJ, jointly analytic in p and t. -/
theorem jointRadialJ_analytic
    (H : P × ℂ → ℂ) (p0 : P)
    (hH : AnalyticAt ℂ H (p0, 0)) :
    AnalyticAt ℂ
      (fun x : P × ℂ =>
        radialJ (fun t => H (x.1, t)) x.2)
      (p0, 0) := by

  have hh := jointRadial_analytic H p0 2 2 hH

  simpa only [radialJ] using
    (show AnalyticAt ℂ
      (fun x : P × ℂ =>
        (2 : ℂ) *
          ∫ s in (0 : ℝ)..1,
            (s : ℂ) ^ 2 *
              H (x.1, (s : ℂ) ^ 2 * x.2))
      (p0, 0) from analyticAt_const.mul hh)

/-- The partial derivative in the t coordinate. -/
def jointDt (F : P × ℂ → ℂ)
    (x : P × ℂ) : ℂ :=
  fderiv ℂ F x (0, 1)

theorem jointDt_analytic
    (F : P × ℂ → ℂ) (p0 : P)
    (hF : AnalyticAt ℂ F (p0, 0)) :
    AnalyticAt ℂ (jointDt F) (p0, 0) := by

  exact
    (ContinuousLinearMap.apply ℂ ℂ
      ((0 : P), (1 : ℂ))).analyticAt _
        |>.comp hF.fderiv

/-- The regular coefficient of t in
F(p,t)-F(p,0), with no division by t. -/
def jointDivided (F : P × ℂ → ℂ)
    (x : P × ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1,
    jointDt F (x.1, (s : ℂ) * x.2)

theorem jointDivided_analytic
    (F : P × ℂ → ℂ) (p0 : P)
    (hF : AnalyticAt ℂ F (p0, 0)) :
    AnalyticAt ℂ (jointDivided F) (p0, 0) := by

  unfold jointDivided
  simpa only [pow_one, pow_zero, one_mul] using
    jointRadial_analytic
      (jointDt F) p0 1 0
      (jointDt_analytic F p0 hF)

/-- Exact local analytic division by the last
coordinate, including t = 0. -/
theorem jointDivided_factor
    (F : P × ℂ → ℂ) (p0 : P)
    (hF : AnalyticAt ℂ F (p0, 0)) :
    ∀ᶠ x in 𝓝 (p0, (0 : ℂ)),
      F x =
        F (x.1, 0) + x.2 * jointDivided F x := by

  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      hF.eventually_analyticAt

  filter_upwards [
    Metric.ball_mem_nhds
      (p0, (0 : ℂ)) hr] with x hx

  let W (s : ℝ) : P × ℂ :=
    (x.1, (s : ℂ) * x.2)

  have hW (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      W s ∈ ball (p0, (0 : ℂ)) r := by

    have hcontract :
        ‖jointScale 1 s (x - (p0, 0))‖ ≤
          ‖x - (p0, 0)‖ :=
      calc
        _ ≤ ‖jointScale (P := P) 1 s‖ * ‖x - (p0, (0 : ℂ))‖ :=
          (jointScale (P := P) 1 s).le_opNorm _
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _)
          (jointScale_norm (P := P) 1 hs)

    have hEq :
        W s - (p0, 0) =
          jointScale 1 s (x - (p0, 0)) := by

      rw [jointScale_apply]
      ext <;> simp [W]

    rw [mem_ball, dist_eq_norm, hEq]

    exact hcontract.trans_lt
      (by simpa only [mem_ball, dist_eq_norm]
        using hx)

  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt
        (fun s : ℝ => F (W s))
        (x.2 * jointDt F (W s)) s := by

    intro s hs

    have hPath :
        HasDerivAt
          (fun v : ℂ => (x.1, v * x.2))
          (0, x.2) (s : ℂ) :=

      (hasDerivAt_const (s : ℂ) x.1).prodMk
        (by simpa using
          (hasDerivAt_id' (s : ℂ)).mul_const x.2)

    have hD :=
      (hball (W s) (hW s hs)).differentiableAt.hasFDerivAt.comp_hasDerivAt
          (s : ℂ) hPath

    have hReal := hD.comp_ofReal

    have heq :
        fderiv ℂ F (W s) (0, x.2) =
          x.2 * jointDt F (W s) := by

      calc
        _ = fderiv ℂ F (W s) (x.2 • ((0 : P), (1 : ℂ))) := by
          congr 1
          simp
        _ = _ := by
          rw [map_smul]
          rfl

    change HasDerivAt
      (fun s : ℝ => F (W s))
      (fderiv ℂ F (W s) (0, x.2)) s at hReal

    rwa [heq] at hReal

  have hWcont : Continuous W := by
    unfold W
    fun_prop

  have hDtCont :
      ContinuousOn (fun s => jointDt F (W s))
        (Icc (0 : ℝ) 1) := by

    have hDt :
        ContinuousOn (jointDt F)
          (ball (p0, (0 : ℂ)) r) := by

      intro v hv

      have ha :
          AnalyticAt ℂ (jointDt F) v :=
        (ContinuousLinearMap.apply ℂ ℂ
          ((0 : P), (1 : ℂ))).analyticAt _
            |>.comp (hball v hv).fderiv

      exact ha.continuousAt.continuousWithinAt

    exact hDt.comp hWcont.continuousOn hW

  have hi :
      IntervalIntegrable
        (fun s => x.2 * jointDt F (W s))
        volume 0 1 :=
    (continuousOn_const.mul hDtCont).intervalIntegrable_of_Icc (by norm_num)

  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (fun s hs => hd s
        (by have hz : (0 : ℝ) ≤ 1 := by norm_num
            simpa only [uIcc_of_le hz] using hs))
      hi

  rw [intervalIntegral.integral_const_mul] at hFTC

  have hEq :
      x.2 * jointDivided F x =
        F x - F (x.1, 0) := by
    simpa [jointDivided, W] using hFTC

  linear_combination -hEq

end

end Nuttall.DeficitII
