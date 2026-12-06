import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Nuttall

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-- Integrating a continuous function from any point is legitimate once
its upper tail at one point is absolutely integrable. -/
theorem continuous_integrableOn_Ici_of_tail {g : ℝ → ℝ} (hc : Continuous g)
    {a : ℝ} (hi : IntegrableOn g (Ici a)) (t : ℝ) :
    IntegrableOn g (Ici t) := by
  have hf : IntegrableOn g (Icc (min t a) a) := hc.integrableOn_Icc
  apply (integrableOn_union.mpr ⟨hf, hi⟩).mono_set
  intro x hx
  exact (le_total x a).elim
    (fun h => Or.inl ⟨(min_le_left _ _).trans hx,h⟩)
    (fun h => Or.inr h)

noncomputable def genericTail (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ici t, g s

theorem genericTail_hasDerivAt {g : ℝ → ℝ} (hc : Continuous g)
    {a : ℝ} (hi : IntegrableOn g (Ici a)) (t : ℝ) :
    HasDerivAt (genericTail g) (-g t) t := by
  have hfun :
      (fun u : ℝ => genericTail g a - ∫ x in a..u, g x) = genericTail g := by
    funext u
    have h := intervalIntegral.integral_Ici_sub_Ici' hi
      (continuous_integrableOn_Ici_of_tail hc hi u)
    change genericTail g a - genericTail g u = (∫ x in a..u, g x) at h
    linarith
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    (hc.aestronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt
  simpa only [hfun] using hd.const_sub (genericTail g a)

theorem iteratedDeriv_genericTail_succ {g : ℝ → ℝ} (hc : Continuous g)
    {a : ℝ} (hi : IntegrableOn g (Ici a)) (d : ℕ) (t : ℝ) :
    iteratedDeriv (d+1) (genericTail g) t = -iteratedDeriv d g t := by
  have he : deriv (genericTail g) = -g :=
    funext fun x => (genericTail_hasDerivAt hc hi x).deriv
  rw [iteratedDeriv_succ',he,iteratedDeriv_neg d g t]

theorem iteratedDeriv_genericTail_eq_integral {g : ℝ → ℝ} {a t : ℝ}
    (ht : a ≤ t) (hc : Continuous g) (hi : IntegrableOn g (Ici a))
    (d : ℕ) (hs : ContDiff ℝ (d : ℕ) g)
    (hI : IntegrableOn (iteratedDeriv d g) (Ici a))
    (hlim : ∀ j < d, Tendsto (iteratedDeriv j g) atTop (𝓝 0)) :
    iteratedDeriv d (genericTail g) t = ∫ s in Ioi t, iteratedDeriv d g s := by
  cases d with
  | zero => simp only [iteratedDeriv_zero,genericTail,integral_Ici_eq_integral_Ioi]
  | succ d =>
    have hd (x : ℝ) : HasDerivAt (iteratedDeriv d g) (iteratedDeriv (d+1) g x) x := by
      rw [iteratedDeriv_succ]
      exact (hs.differentiable_iteratedDeriv d (by exact_mod_cast Nat.lt_succ_self d)
        x).hasDerivAt
    have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
      (hI.mono_set (fun _ hx => ht.trans hx.le)) (hlim d (Nat.lt_succ_self d))
    rw [iteratedDeriv_genericTail_succ hc hi]
    simpa only [zero_sub] using H.symm

#print axioms iteratedDeriv_genericTail_eq_integral

end Nuttall
