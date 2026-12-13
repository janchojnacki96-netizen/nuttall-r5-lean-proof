import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Metric Filter
open scoped Topology

noncomputable section

theorem tempoSaddle_common_multiplier_bounds
    {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (H : P × ℂ → ℂ) (p0 : P)
    (hH : AnalyticAt ℂ H (p0, 0))
    (hzero : H (p0, 0) = 1) :
    ∃ r > 0, ∃ M > 0,
      ∀ p : P, ‖p - p0‖ < r →
      ∀ t ∈ ball (0 : ℂ) r,
        AnalyticAt ℂ (fun v => H (p, v)) t ∧
        ‖H (p, t)‖ ≤ 2 ∧
        ‖deriv (fun v => H (p, v)) t‖ ≤ M := by

  let M := ‖fderiv ℂ H (p0, 0)‖ + 1

  have hM : 0 < M := by
    unfold M
    positivity

  have hbound :
      ∀ᶠ x in 𝓝 (p0, (0 : ℂ)), ‖H x‖ < 2 :=
    Filter.Tendsto.eventually_lt_const
      (show ‖H (p0, (0 : ℂ))‖ < (2 : ℝ) by rw [hzero, norm_one]; norm_num)
      hH.continuousAt.norm

  have hdbound :
      ∀ᶠ x in 𝓝 (p0, (0 : ℂ)),
        ‖fderiv ℂ H x‖ < M :=
    Filter.Tendsto.eventually_lt_const
      (by unfold M; linarith)
      hH.fderiv.continuousAt.norm

  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (hH.eventually_analyticAt.and
        (hbound.and hdbound))

  refine ⟨r, hr, M, hM, ?_⟩

  intro p hp t ht

  have hmem : (p, t) ∈ ball (p0, (0 : ℂ)) r := by
    rw [mem_ball, Prod.dist_eq,
      dist_eq_norm p p0, dist_zero_right]
    exact max_lt hp
      (by simpa [mem_ball, dist_zero_right] using ht)

  obtain ⟨ha, hn, hd⟩ := hball (p, t) hmem

  have hslice :
      AnalyticAt ℂ (fun v : ℂ => (p, v)) t :=
    analyticAt_const.prod analyticAt_id

  have hpath :
      HasDerivAt (fun v : ℂ => (p, v)) (0, 1) t :=
    (hasDerivAt_const t p).prodMk (hasDerivAt_id' t)

  have hder :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt
      t hpath

  refine ⟨ha.comp hslice, hn.le, ?_⟩

  change ‖deriv (H ∘ Prod.mk p) t‖ ≤ M
  rw [hder.deriv]

  calc
    _ ≤ ‖fderiv ℂ H (p, t)‖ *
        ‖((0 : P), (1 : ℂ))‖ :=
      (fderiv ℂ H (p, t)).le_opNorm _
    _ = ‖fderiv ℂ H (p, t)‖ := by
      simp [Prod.norm_def]
    _ ≤ M := hd.le

theorem tempoSaddle_uniform_H_difference
    (H : ℂ → ℂ) {r M : ℝ} {t : ℂ}
    (hr : 0 < r)
    (ht : t ∈ ball (0 : ℂ) r)
    (hH : ∀ v ∈ ball (0 : ℂ) r,
      AnalyticAt ℂ H v ∧ ‖deriv H v‖ ≤ M) :
    ‖H t - H 0‖ ≤ M * ‖t‖ := by

  have hc : Convex ℝ (ball (0 : ℂ) r) := convex_ball _ _
  have hh :=
    hc.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => (hH v hv).1.differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun v hv => (hH v hv).2)
        (mem_ball_self hr) ht

  simpa using hh

end

end Nuttall.DeficitII
