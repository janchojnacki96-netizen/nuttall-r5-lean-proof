import Nuttall.DeficitIISaddleLocalBranch
import Nuttall.DeficitIEndpointPhaseFTC
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative
open Nuttall.DeficitI.EndpointLogDifference
open Nuttall.DeficitI.EndpointPhaseFTC

open scoped Interval Topology

noncomputable section

/-- Literal physical sheet difference in the
vertical square-root coordinate of Tempo §5. -/
def tempoSaddleLiftedPhase
    (a b u h R lam e : ℝ)
    (alpha z : ℂ) : ℂ :=
  physicalLocalPhase a u h R lam e
    ((a : ℂ) + (b : ℂ) * I)
    (((2 * b : ℝ) : ℂ) * I)
    (alpha * (Real.sqrt (2 * b) : ℂ))
    (alpha * z)

/-- The upper vertical rotation preserves the
literal physical derivative and radial primitive.

No assumption a >= 0. -/
theorem tempoSaddle_lifted_phase_radial
    {a b u h R lam e : ℝ}
    {alpha : ℂ}
    (halpha : alpha ^ 2 = I)
    (hu : 0 < u)
    (hb : 0 < b)
    (hR : 0 < R)
    (ha : a = u - h)
    (hb2 : b ^ 2 = 4 * u * h)
    (hs : R = u + h)
    (hl : lam = h * (2 / R + e))
    (hH : AnalyticAt ℂ
      (tempoSaddleH a b u h R e) 0) :
    ∃ r > 0, ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt
        (tempoSaddleLiftedPhase a b u h R lam e alpha)
        (2 * I * z ^ 2 *
          tempoSaddleH a b u h R e (z ^ 2)) z ∧
      tempoSaddleLiftedPhase a b u h R lam e alpha z =
        I * z ^ 3 *
          radialJ (tempoSaddleH a b u h R e) (z ^ 2) := by

  let A : ℂ := (a : ℂ) + (b : ℂ) * I
  let c : ℂ := (((2 * b : ℝ) : ℂ) * I)
  let B0 : ℂ := alpha * (Real.sqrt (2 * b) : ℂ)

  let H := tempoSaddleH a b u h R e
  let Phi := tempoSaddleLiftedPhase a b u h R lam e alpha

  have hAre : A.re = a := by
    simp [A]

  have hA :
      (A - (a : ℂ)) ^ 2 =
        -(4 * (u : ℂ) * (h : ℂ)) := by
    apply Complex.ext <;>
      simp [A, pow_two, Complex.mul_re,
        Complex.mul_im] <;>
      nlinarith only [hb2]

  have hc : c = 2 * (A - (a : ℂ)) := by
    dsimp [c, A]
    push_cast
    ring

  have hbc : ((2 * b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) hb.ne')

  have hc0 : c ≠ 0 :=
    mul_ne_zero hbc Complex.I_ne_zero

  have hsq :
      (Real.sqrt (2 * b) : ℂ) ^ 2 =
        ((2 * b : ℝ) : ℂ) := by
    exact_mod_cast
      Real.sq_sqrt (show 0 ≤ 2 * b by positivity)

  have hB0 : B0 ^ 2 = c := by
    dsimp [B0, c]
    rw [mul_pow, halpha, hsq]
    ring

  have hnormSq : ‖alpha‖ ^ 2 = 1 := by
    rw [← Complex.norm_pow, halpha, Complex.norm_I]

  have hnorm : ‖alpha‖ = 1 := by
    have hh :
        (‖alpha‖ - 1) * (‖alpha‖ + 1) = 0 := by
      nlinarith only [hnormSq]
    rcases mul_eq_zero.mp hh with h | h <;>
      linarith [norm_nonneg alpha]

  -- Exact transformation of the normalized root.
  have hrotH (t : ℂ) :
      alpha *
        endpointH c B0
          (fun xi => phaseM u h R e (A + xi))
          (I * t) = H t := by

    have harg :
        (I * t) / c =
          t / ((2 * b : ℝ) : ℂ) := by
      dsimp [c]
      field_simp [hbc, Complex.I_ne_zero] <;> ring

    have hroot :
        rootFactor c B0 (I * t) =
          alpha *
            rootFactor ((2 * b : ℝ) : ℂ)
              (Real.sqrt (2 * b) : ℂ) t := by
      unfold rootFactor
      rw [harg]
      dsimp [B0]
      ring

    rw [endpointH, hroot]

    calc
      _ = alpha ^ 2 *
          (rootFactor ((2 * b : ℝ) : ℂ)
            (Real.sqrt (2 * b) : ℂ) t *
            phaseM u h R e (A + I * t)) := by ring
      _ = H t := by rw [halpha]; rfl

  obtain ⟨r1, hr1, hdG⟩ :=
    liftedG_derivatives_local
      hu hR hs hl ha hAre hA hc hc0 hB0

  obtain ⟨r2, hr2, hlogs⟩ :=
    lifted_log_difference_local
      hu ha hAre hA hc hc0 hB0

  obtain ⟨r3, hr3, hHball⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      hH.eventually_analyticAt

  let r := min r1 (min r2 (min 1 r3))

  have hr : 0 < r :=
    lt_min hr1 (lt_min hr2 (lt_min zero_lt_one hr3))

  have hr1' : r ≤ r1 := min_le_left _ _

  have hr2' : r ≤ r2 :=
    (min_le_right _ _).trans (min_le_left _ _)

  have hr3' : r ≤ r3 :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))

  have hrle : r ≤ 1 :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))

  have hrSq : r ^ 2 ≤ r3 := by
    have hh :=
      mul_le_mul_of_nonneg_left hrle hr.le
    nlinarith only [hh, hr3']

  have hder : ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt Phi
        (2 * z ^ 2 * (I * H (z ^ 2))) z := by

    intro z hz

    have hv : alpha * z ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right,
        Complex.norm_mul, hnorm, one_mul]
      simpa only [mem_ball, dist_zero_right] using hz

    obtain ⟨hp, hm⟩ :=
      hdG (alpha * z) (ball_subset_ball hr1' hv)

    obtain ⟨_, _, hrat, hlog⟩ :=
      hlogs (alpha * z) (ball_subset_ball hr2' hv)

    have hd :=
      physical_phase_deriv_of_sheets
        hp hm hrat hlog

    have hrot :
        HasDerivAt (fun v : ℂ => alpha * v) alpha z := by
      simpa only [mul_one] using
        (hasDerivAt_id' z).const_mul alpha

    have hh := hd.comp z hrot

    change HasDerivAt Phi
      ((2 * (alpha * z) ^ 2 *
        endpointH c B0
          (fun xi => phaseM u h R e (A + xi))
          ((alpha * z) ^ 2)) * alpha) z at hh

    have heq :
        (2 * (alpha * z) ^ 2 *
          endpointH c B0
            (fun xi => phaseM u h R e (A + xi))
            ((alpha * z) ^ 2)) * alpha =
        2 * z ^ 2 * (I * H (z ^ 2)) := by

      rw [mul_pow, halpha]

      calc
        _ = 2 * I * z ^ 2 *
            (alpha *
              endpointH c B0
                (fun xi => phaseM u h R e (A + xi))
                (I * z ^ 2)) := by ring
        _ = _ := by rw [hrotH]; ring

    rwa [heq] at hh

  have hzero : Phi 0 = 0 := by
    simpa [Phi, tempoSaddleLiftedPhase, A, c, B0] using
      physicalLocalPhase_zero a u h R lam e A c B0

  have hcont :
      ContinuousOn (fun t => I * H t)
        (ball (0 : ℂ) (r ^ 2)) := by

    apply continuousOn_const.mul
    intro t ht
    exact
      (hHball t
        (ball_subset_ball hrSq ht)).continuousAt.continuousWithinAt

  refine ⟨r, hr, ?_⟩
  intro z hz

  constructor

  · convert hder z hz using 1 <;> ring

  · have hh :=
      lifted_phase_eq_radial
        hr hz hzero hder hcont

    have hJ :
        radialJ (fun t => I * H t) (z ^ 2) =
          I * radialJ H (z ^ 2) := by

      unfold radialJ

      have heq :
          (fun s : ℝ =>
            (s : ℂ) ^ 2 *
              (I * H ((s : ℂ) ^ 2 * z ^ 2))) =
          (fun s : ℝ =>
            I * ((s : ℂ) ^ 2 *
              H ((s : ℂ) ^ 2 * z ^ 2))) := by
        funext s
        ring

      rw [heq, intervalIntegral.integral_const_mul]
      ring

    rw [liftedPhase, hJ] at hh
    exact hh.trans (by ring)

end

end Nuttall.DeficitII
