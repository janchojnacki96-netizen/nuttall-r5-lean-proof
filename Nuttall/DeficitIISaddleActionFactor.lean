import Nuttall.DeficitIISaddleJointBranch
import Nuttall.DeficitIISaddleActionLift
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Filter
open scoped Topology

noncomputable section

/-- Analytic candidate for the fifth-order remainder.

hs is the multiplier evaluated at z².
No division by epsilon occurs. -/
def tempoSaddleActionRemainder
    (B z h0 hs h1 j1 : ℂ) : ℂ :=
  Complex.I * (B / hs) ^ 5 *
    (j1 +
      z ^ 2 * h1 ^ 2 / h0 +
      z ^ 4 * h1 ^ 3 / (3 * h0 ^ 2))

/-- Exact cancellation at the stationary point. -/
theorem tempoSaddle_action_factor
    {B e z A h0 hs h1 j1 J S : ℂ}
    (h0ne : h0 ≠ 0)
    (hsne : hs ≠ 0)
    (hstation : z * hs = B * e)
    (hH : hs = h0 + z ^ 2 * h1)
    (hJ : J = (2 / 3 : ℂ) * h0 + z ^ 2 * j1)
    (hS : S =
      Complex.I * z ^ 3 * J -
        (B * e) * (A + Complex.I * z ^ 2)) :
    S + B * e * A +
      Complex.I * (B * e) ^ 3 / (3 * h0 ^ 2) =
        e ^ 5 *
          tempoSaddleActionRemainder
            B z h0 hs h1 j1 := by

  have hz : z = e * (B / hs) := by
    have hh :=
      (eq_div_iff hsne).mpr hstation

    calc
      z = (B * e) / hs := hh
      _ = e * (B / hs) := by ring

  have hz5 :
      z ^ 5 = e ^ 5 * (B / hs) ^ 5 := by
    rw [hz, mul_pow]

  calc
    _ = Complex.I * z ^ 5 *
        (j1 +
          z ^ 2 * h1 ^ 2 / h0 +
          z ^ 4 * h1 ^ 3 / (3 * h0 ^ 2)) := by

      rw [hS, ← hstation, hH, hJ]
      field_simp [h0ne] <;> ring

    _ = _ := by
      rw [hz5, tempoSaddleActionRemainder]
      ring

/-- Analyticity of the explicit remainder on the
two-dimensional real parameter space. -/
theorem tempoSaddle_action_remainder_analytic
    {p0 : TempoParam}
    {z h0 hs h1 j1 : TempoParam → ℂ}
    (B : ℂ)
    (hz : AnalyticAt ℝ z p0)
    (hh0 : AnalyticAt ℝ h0 p0)
    (hhs : AnalyticAt ℝ hs p0)
    (hh1 : AnalyticAt ℝ h1 p0)
    (hj1 : AnalyticAt ℝ j1 p0)
    (h0ne : h0 p0 ≠ 0)
    (hsne : hs p0 ≠ 0) :
    AnalyticAt ℝ
      (fun p =>
        tempoSaddleActionRemainder
          B (z p) (h0 p) (hs p) (h1 p) (j1 p))
      p0 := by

  have hV : AnalyticAt ℝ
      (fun p => B / hs p) p0 :=
    analyticAt_const.div hhs hsne

  have h2 : AnalyticAt ℝ
      (fun p =>
        z p ^ 2 * h1 p ^ 2 / h0 p) p0 :=
    ((hz.pow 2).mul (hh1.pow 2)).div hh0 h0ne

  have hd : AnalyticAt ℝ
      (fun p => (3 : ℂ) * h0 p ^ 2) p0 :=
    analyticAt_const.mul (hh0.pow 2)

  have hdne : (3 : ℂ) * h0 p0 ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num)
      (pow_ne_zero _ h0ne)

  have h3 : AnalyticAt ℝ
      (fun p =>
        z p ^ 4 * h1 p ^ 3 /
          (3 * h0 p ^ 2)) p0 :=
    ((hz.pow 4).mul (hh1.pow 3)).div hd hdne

  have hi : AnalyticAt ℝ
      (fun _ : TempoParam => Complex.I) p0 :=
    analyticAt_const

  exact
    (hi.mul (hV.pow 5)).mul
      ((hj1.add h2).add h3)

/-- Joint analyticity yields a common local bound
on both the remainder and its full real derivative.

In particular, this is stronger than pointwise
big-O along an admissible parameter sequence. -/
theorem tempoSaddle_remainder_uniform_C1
    {R : TempoParam → ℂ}
    {p0 : TempoParam}
    (hR : AnalyticAt ℝ R p0) :
    ∃ C > 0, ∀ᶠ p in 𝓝 p0,
      DifferentiableAt ℝ R p ∧
      ‖R p‖ ≤ C ∧
      ‖fderiv ℝ R p‖ ≤ C := by

  let C :=
    ‖R p0‖ + ‖fderiv ℝ R p0‖ + 1

  have hC : 0 < C := by
    dsimp [C]
    positivity

  have hC1 : ‖R p0‖ < C := by
    dsimp [C]
    linarith [norm_nonneg (fderiv ℝ R p0)]

  have hC2 : ‖fderiv ℝ R p0‖ < C := by
    dsimp [C]
    linarith [norm_nonneg (R p0)]

  have hlim1 :
      Tendsto (fun p => ‖R p‖)
        (𝓝 p0) (𝓝 ‖R p0‖) :=
    hR.continuousAt.norm

  have hlim2 :
      Tendsto (fun p => ‖fderiv ℝ R p‖)
        (𝓝 p0) (𝓝 ‖fderiv ℝ R p0‖) :=
    hR.fderiv.continuousAt.norm

  refine ⟨C, hC, ?_⟩

  filter_upwards
    [hR.eventually_analyticAt,
      Filter.Tendsto.eventually_lt_const hC1 hlim1,
      Filter.Tendsto.eventually_lt_const hC2 hlim2]
    with p hp h1 h2

  exact ⟨hp.differentiableAt, h1.le, h2.le⟩

end

end Nuttall.DeficitII
