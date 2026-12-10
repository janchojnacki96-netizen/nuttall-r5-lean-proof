import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Compact analytic graph pieces have finitely many height cuts, unless
they are genuinely horizontal. Apply the result piecewise on the closed
analytic extensions of a clamped-polynomial lens transition; it is not
true for an arbitrary C² curve. -/

open Filter Topology Set

namespace Nuttall.DeficitI

/-- On a connected analytic neighborhood, the compact parameter segment
meets finitely many critical heights, or the height is locally constant
throughout that neighborhood. Strict monotonicity on each remaining
open parameter interval follows by the sign of the continuous derivative. -/
theorem analyticHeight_finite_critical_or_deriv_zero
    {h : ℝ → ℝ} {K U : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ U)
    (hU : IsPreconnected U) (ha : AnalyticOnNhd ℝ h U) :
    EqOn (deriv h) 0 U ∨ (K ∩ {s : ℝ | deriv h s = 0}).Finite := by
  rcases ha.deriv.eqOn_zero_or_eventually_ne_zero_of_preconnected hU with hzero | hne
  · exact Or.inl hzero
  · right
    have H : {s : ℝ | deriv h s ≠ 0} ∈ codiscreteWithin K :=
      hne.filter_mono (codiscreteWithin.mono hKU)
    convert hK.finite_sdiff_of_mem_codiscreteWithin H using 1
    ext s
    simp

/-- When the first alternative occurs on a closed parameter interval the
height is exactly constant, so the boundary is treated as horizontal
rather than fed to an inverse-height chart. -/
theorem analyticHeight_constant_of_deriv_zero
    {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : AnalyticOnNhd ℝ h (Icc a b))
    (hzero : EqOn (deriv h) 0 (Icc a b)) : EqOn h (fun _ => h a) (Icc a b) := by
  have HC := ha.continuousOn
  have hd : DifferentiableOn ℝ h (interior (Icc a b)) :=
    fun x hx => (ha x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have Hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) HC hd
    (fun x hx => by rw [hzero (interior_subset hx)]; exact le_rfl)
  have Ha := antitoneOn_of_deriv_nonpos (convex_Icc a b) HC hd
    (fun x hx => by rw [hzero (interior_subset hx)]; exact le_rfl)
  intro x hx
  exact le_antisymm (Ha ⟨le_rfl,hab⟩ hx hx.1) (Hm ⟨le_rfl,hab⟩ hx hx.1)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.analyticHeight_finite_critical_or_deriv_zero
#print axioms Nuttall.DeficitI.analyticHeight_constant_of_deriv_zero
