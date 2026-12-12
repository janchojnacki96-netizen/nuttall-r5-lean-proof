import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Metric Set Filter
open scoped Topology
noncomputable section

/-- Two holomorphic branches already extending across a common
nonzero oblique ray have the same germ if their values agree on the
ordinary ray near the chosen point. In this application the identity
principle is stronger and simpler than an additional Morera stitching. -/
theorem oblique_analytic_germs_eq_of_radial_agreement
    {F G : ℂ → ℂ} {l : ℂ} (hl : l ≠ 0)
    (hF : AnalyticAt ℂ F l) (hG : AnalyticAt ℂ G l)
    (hRay : Filter.Eventually (fun t : ℝ => F ((1+(t:ℂ))*l) = G ((1+(t:ℂ))*l)) (𝓝 (0:ℝ))) :
    F =ᶠ[𝓝 l] G := by
  let ray := fun t : ℝ => (1+(t:ℂ))*l
  have hc : Continuous ray := (continuous_const.add Complex.continuous_ofReal).mul continuous_const
  have hray₀ : ray 0 = l := by simp [ray]
  have hT : Tendsto ray (𝓝[≠] (0:ℝ)) (𝓝[≠] l) := by
    apply tendsto_inf.mpr
    constructor
    · rw [← hray₀]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · apply tendsto_principal.mpr
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      change ray t ≠ l
      intro H
      have hDiff : (t:ℂ)*l = 0 := by
        dsimp only [ray] at H
        linear_combination H
      exact ht (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hDiff).resolve_right hl))
  have hEqFreq : ∃ᶠ z in 𝓝[≠] l, F z = G z := by
    by_contra! hn
    have H := hT.eventually hn
    have He := hRay.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
    have Hfalse : ∀ᶠ t in 𝓝[≠] (0:ℝ), False := by
      filter_upwards [H,He] with t ht hg
      exact ht hg
    exact (NormedField.nhdsNE_neBot (0:ℝ)).ne (Filter.eventually_false_iff_eq_bot.mp Hfalse)
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hF.eventually_analyticAt.and hG.eventually_analyticAt)
  have hF' : AnalyticOnNhd ℂ F (ball l r) := fun z hz => (hBall z hz).1
  have hG' : AnalyticOnNhd ℂ G (ball l r) := fun z hz => (hBall z hz).2
  have hEq := hF'.eqOn_of_preconnected_of_frequently_eq hG'
    (convex_ball l r).isPreconnected (mem_ball_self hr) hEqFreq
  filter_upwards [ball_mem_nhds l hr] with z hz
  exact hEq hz

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.oblique_analytic_germs_eq_of_radial_agreement
