import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open Complex Filter
open scoped Topology

/-- The equation w(x) exp(w(x)) = w₀ exp(w₀) exp(−x) has a local
analytic branch through any w₀ away from the critical point −1. -/
theorem exists_phiOscillationSaddleBranch (w₀ : ℂ) (h₀ : 1+w₀ ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 = w₀ ∧
      (∀ᶠ x : ℂ in 𝓝 0, w x * exp (w x) = w₀*exp w₀*exp (-x)) ∧
      HasDerivAt w (-w₀/(1+w₀)) 0 := by
  let f (z : ℂ) := z*exp z
  have hf : AnalyticAt ℂ f w₀ :=
    analyticAt_id.mul analyticAt_cexp
  have hd : deriv f w₀ = (1+w₀)*exp w₀ := by
    have h : HasDerivAt f (1*exp w₀+w₀*exp w₀) w₀ :=
      (hasDerivAt_id w₀).mul (hasDerivAt_exp w₀)
    simpa only [add_mul] using h.deriv
  have hn : deriv f w₀ ≠ 0 := by
    rw [hd]
    exact mul_ne_zero h₀ (exp_ne_zero _)
  let g := hf.hasStrictDerivAt.localInverse f (deriv f w₀) w₀ hn
  have hg : AnalyticAt ℂ g (f w₀) := hf.analyticAt_localInverse hn
  have hgw : g (f w₀) = w₀ := HasStrictFDerivAt.localInverse_apply_image ..
  let q (x : ℂ) := f w₀ * exp (-x)
  have hq₀ : q 0 = f w₀ := by simp [q]
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.mul (analyticAt_cexp.comp analyticAt_id.neg)
  have hqd : HasDerivAt q (-(f w₀)) 0 := by
    have h := ((hasDerivAt_exp (- (0:ℂ))).comp 0 (hasDerivAt_id (0:ℂ)).neg).const_mul (f w₀)
    simpa only [q, Function.comp_apply, id_eq, neg_zero, exp_zero, one_mul, mul_neg, mul_one] using h
  have hgq : AnalyticAt ℂ g (q 0) := by rwa [hq₀]
  refine ⟨g ∘ q, hgq.comp hq, by simpa only [Function.comp_apply, hq₀] using hgw, ?_, ?_⟩
  · have hr : ∀ᶠ z in 𝓝 (f w₀), f (g z) = z :=
      HasStrictDerivAt.eventually_right_inverse hf.hasStrictDerivAt hn
    have ht : Tendsto q (𝓝 0) (𝓝 (f w₀)) := hq₀ ▸ hq.continuousAt
    exact ht.eventually hr
  · have hgd : HasDerivAt g (deriv f w₀)⁻¹ (q 0) := by
      rw [hq₀]
      exact (hf.hasStrictDerivAt.to_localInverse hn).hasDerivAt
    have he : (deriv f w₀)⁻¹ * (-(f w₀)) = -w₀/(1+w₀) := by
      rw [hd]
      dsimp [f]
      field_simp [h₀, exp_ne_zero]
    rw [← he]
    exact hgd.comp 0 hqd

#print axioms exists_phiOscillationSaddleBranch

end Nuttall
