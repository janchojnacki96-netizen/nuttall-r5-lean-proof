import Nuttall.DeficitIISaddleJointMultiplier
import Nuttall.DeficitIISaddleCommonMultiplier
import Nuttall.DeficitIISaddleActionLift
import Nuttall.DeficitIISaddleCenterStability
import Nuttall.DeficitIISaddleSecondDerivative
import Nuttall.DeficitIILimitingSaddleProfile
import Nuttall.DeficitIIVerticalPhaseDecay
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology ComplexConjugate

noncomputable section

def c17Params
    (a b u h R e : ℝ) : TempoJointParams :=
  ![(a : ℂ), (b : ℂ), (u : ℂ),
    (h : ℂ), (R : ℂ), (e : ℂ),
    (Real.sqrt (2*b) : ℂ)]

/-- D13c + D14c1 on the actual physical
multiplier, with a common parameter radius. -/
theorem c17_literal_multiplier_bounds :
    ∃ r > 0, ∃ M > 0,
      ∀ a b u h R e : ℝ,
        ‖c17Params a b u h R e -
          tempoJointBase.1‖ < r →
        ∀ t ∈ ball (0 : ℂ) r,
          AnalyticAt ℂ
            (tempoSaddleH a b u h R e) t ∧
          ‖tempoSaddleH a b u h R e t‖ ≤ 2 ∧
          ‖deriv
            (tempoSaddleH a b u h R e) t‖ ≤ M := by

  have hs : Real.sqrt (2*(2 : ℝ)) = 2 := by
    rw [show (2 : ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

  have hzero :
      tempoJointH (tempoJointBase.1, 0) = 1 := by

    have H :=
      tempoJointH_literal 0 2 1 1 2 0 0

    rw [hs, tempoSaddleH_limit_value] at H

    simpa [tempoJointBase] using H

  obtain ⟨r, hr, M, hM, H⟩ :=
    tempoSaddle_common_multiplier_bounds
      tempoJointH tempoJointBase.1
      tempoJointH_analytic hzero

  refine ⟨r, hr, M, hM, ?_⟩

  intro a b u h R e hp t ht

  have heq :
      (fun v : ℂ =>
        tempoJointH (c17Params a b u h R e, v)) =
      tempoSaddleH a b u h R e := by

    funext v

    exact tempoJointH_literal a b u h R e v

  have hh :=
    H (c17Params a b u h R e) hp t ht

  rw [heq] at hh
  exact ⟨hh.1, by simpa only [congrFun heq t] using hh.2.1, hh.2.2⟩

/-- Uniform fifth-order radial error.

Unlike the stationary-action estimate in D11c,
this applies at every point of the transition
profile, not just the saddle. -/
theorem c17_radial_error
    (H Phi : ℂ → ℂ)
    (r M : ℝ) (z : ℂ)
    (hr : 0 < r)
    (hM : 0 ≤ M)
    (hz : z ∈ ball (0 : ℂ) r)
    (hzero : Phi 0 = 0)
    (hH : ∀ t ∈ ball (0 : ℂ) (r^2),
      AnalyticAt ℂ H t ∧ ‖deriv H t‖ ≤ M)
    (hPhi : ∀ ξ ∈ ball (0 : ℂ) r,
      HasDerivAt Phi
        (2*I*ξ^2*H (ξ^2)) ξ) :
    ‖Phi z-(2/3 : ℂ)*I*z^3*H 0‖ ≤
      2*M*‖z‖^5 := by

  let D := closedBall (0 : ℂ) ‖z‖

  let G : ℂ → ℂ :=
    fun ξ => Phi ξ-(2/3 : ℂ)*I*ξ^3*H 0

  have hzr : ‖z‖ < r := by
    simpa [mem_ball, dist_zero_right] using hz

  have hDn (ξ : ℂ) (hξ : ξ ∈ D) :
      ‖ξ‖ ≤ ‖z‖ := by
    simpa [D, mem_closedBall, dist_zero_right]
      using hξ

  have hDb (ξ : ℂ) (hξ : ξ ∈ D) :
      ξ ∈ ball (0 : ℂ) r := by

    rw [mem_ball, dist_zero_right]

    exact (hDn ξ hξ).trans_lt hzr

  have hDsq (ξ : ℂ) (hξ : ξ ∈ D) :
      ξ^2 ∈ ball (0 : ℂ) (r^2) := by

    rw [mem_ball, dist_zero_right, norm_pow]

    exact pow_lt_pow_left₀
      ((hDn ξ hξ).trans_lt hzr)
      (norm_nonneg ξ)
      (by norm_num)

  have hder (ξ : ℂ) (hξ : ξ ∈ D) :
      HasDerivAt G
        (2*I*ξ^2*(H (ξ^2)-H 0)) ξ := by

    have hp :
        HasDerivAt
          (fun v : ℂ => (2/3 : ℂ)*I*v^3*H 0)
          (2*I*ξ^2*H 0) ξ := by

      convert
        (((hasDerivAt_pow 3 ξ).const_mul
          ((2/3 : ℂ)*I)).mul_const (H 0))
        using 1 <;> ring

    convert (hPhi ξ (hDb ξ hξ)).sub hp
      using 1 <;> ring

  have hbound (ξ : ℂ) (hξ : ξ ∈ D) :
      ‖2*I*ξ^2*(H (ξ^2)-H 0)‖ ≤
        2*M*‖z‖^4 := by

    have hd :=
      tempoSaddle_uniform_H_difference H
        (show 0 < r^2 by positivity)
        (hDsq ξ hξ) hH

    rw [norm_pow] at hd

    calc
      _ = 2*‖ξ‖^2*‖H (ξ^2)-H 0‖ := by
        norm_num [norm_mul, norm_pow, norm_I]
      _ ≤ 2*‖ξ‖^2*(M*‖ξ‖^2) :=
        mul_le_mul_of_nonneg_left hd
          (by positivity)
      _ = 2*M*‖ξ‖^4 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀
            (norm_nonneg ξ) (hDn ξ hξ) 4)
          (by positivity)

  have hc : Convex ℝ D :=
    convex_closedBall _ _

  have h0 : (0 : ℂ) ∈ D :=
    mem_closedBall_self (norm_nonneg z)

  have hzD : z ∈ D := by
    simp [D, mem_closedBall, dist_zero_right]

  have Hdist :=
    hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ hξ =>
        (hder ξ hξ).hasDerivWithinAt)
      hbound h0 hzD

  have hG0 : G 0 = 0 := by
    simp [G, hzero]

  rw [hG0, sub_zero, sub_zero] at Hdist

  calc
    ‖G z‖ ≤ 2*M*‖z‖^4*‖z‖ := Hdist
    _ = _ := by ring

end
end Nuttall.DeficitII
