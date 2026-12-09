import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Entrywise confluence using the mean value theorem rather than
Taylor cancellation. -/

namespace Nuttall.LimitTwo

open Filter Set Function
open scoped fwdDiff Topology

private theorem fwdDiff_hasDerivAt_iter {f g : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt f (g x) x) (h : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt ((Δ_[h])^[n] f) (((Δ_[h])^[n] g) x) x := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change HasDerivAt (fun y => ((Δ_[h])^[n] f) (y+h) - ((Δ_[h])^[n] f) y)
      (((Δ_[h])^[n] g) (x+h) - ((Δ_[h])^[n] g) x) x
    have H (y : ℝ) : HasDerivAt ((Δ_[h])^[n] f) (((Δ_[h])^[n] g) y) y :=
      ih y
    simpa [Pi.sub_def, Function.comp_def] using (((H (x+h)).comp x ((hasDerivAt_id x).add_const h)).sub (ih x))

/-- The normalized n-th forward difference equals the n-th derivative
at some point in the sampling interval. -/
theorem exists_iteratedDeriv_eq_normalized_fwdDiff {f : ℝ → ℝ} (n : ℕ)
    (hf : ContDiff ℝ n f) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ c ∈ Icc a (a + n * h),
      ((Δ_[h])^[n] f) a / h ^ n = iteratedDeriv n f c := by
  induction n generalizing f a with
  | zero => exact ⟨a, by simp, by simp⟩
  | succ n ih =>
    have hd : Differentiable ℝ f := hf.differentiable (by simp)
    let F : ℝ → ℝ := (Δ_[h])^[n] f
    have hF (x : ℝ) : HasDerivAt F (((Δ_[h])^[n] (deriv f)) x) x :=
      fwdDiff_hasDerivAt_iter (fun y => (hd y).hasDerivAt) h n x
    have hr : a < a+h := lt_add_of_pos_right _ hh
    obtain ⟨b, hb, hB⟩ := exists_deriv_eq_slope F hr
      (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => (hF x).differentiableAt.differentiableWithinAt)
    have hdf : ContDiff ℝ n (deriv f) := hf.deriv'
    obtain ⟨c, hc, hC⟩ := ih hdf b
    refine ⟨c, ⟨hb.1.le.trans hc.1, ?_⟩, ?_⟩
    · push_cast
      linarith [hc.2, hb.2]
    · rw [iteratedDeriv_succ', ← hC, iterate_succ_apply', pow_succ]
      change (F (a+h) - F a) / (h^n * h) = _ / h^n
      rw [(hF b).deriv, add_sub_cancel_left] at hB
      rw [hB, div_div, mul_comm h]

/-- Equal-step divided forward differences coalesce to the derivative,
using the right-hand limit relevant for ordered samples. -/
theorem tendsto_normalized_fwdDiff {f : ℝ → ℝ} (n : ℕ) (hf : ContDiff ℝ n f) (a : ℝ) :
    Tendsto (fun h : ℝ => ((Δ_[h])^[n] f) a / h ^ n)
      (𝓝[Set.Ioi 0] 0) (𝓝 (iteratedDeriv n f a)) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ :=
    Metric.continuousAt_iff.mp (hf.continuous_iteratedDeriv' n).continuousAt ε hε
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨δ / ((n : ℝ) + 1), div_pos hδ hn, ?_⟩
  intro h hh hhδ
  have hh' : 0 < h := hh
  have hmul : h * ((n : ℝ) + 1) < δ := by
    apply (lt_div_iff₀ hn).mp
    simpa [Real.dist_eq, abs_of_pos hh'] using hhδ
  obtain ⟨c, hc, hC⟩ := exists_iteratedDeriv_eq_normalized_fwdDiff n hf a hh'
  rw [hC]
  apply hD
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1)]
  nlinarith [hc.2]

/-- Differencing either axis of an additive kernel uses the same
one-variable shift. Mixed entries therefore coalesce at order i+j. -/
theorem tendsto_mixed_normalized_fwdDiff {f : ℝ → ℝ} (i j : ℕ)
    (hf : ContDiff ℝ (i+j : ℕ) f) (a : ℝ) :
    Tendsto (fun h : ℝ =>
      ((Δ_[h])^[i] (fun x : ℝ => ((Δ_[h])^[j] (fun y : ℝ => f (y+x))) 0)) a /
        (h^i * h^j)) (𝓝[Set.Ioi 0] 0) (𝓝 (iteratedDeriv (i+j) f a)) := by
  convert tendsto_normalized_fwdDiff (i+j) hf a using 1
  funext h
  simp_rw [fwdDiff_iter_comp_add, zero_add, ← iterate_add_apply, ← pow_add]

#print axioms exists_iteratedDeriv_eq_normalized_fwdDiff
#print axioms tendsto_normalized_fwdDiff
#print axioms tendsto_mixed_normalized_fwdDiff

end Nuttall.LimitTwo
