import Nuttall.DeficitICauchyRayScaledMellinAdapter
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The numerator at a joined physical tip is the unmodified Mellin
weight times the source polynomial. A compact ball strictly inside
the Mellin half-plane controls both its value and its first derivative. -/
namespace Nuttall.DeficitI

open Complex Metric Set
noncomputable section

theorem physicalY2_numerator_bound_closedBall
    (P : Polynomial ℂ) (q : ℕ) (τ : ℝ) {o : ℂ} {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hc : 1 < d * (o.re-r)) :
    let F := fun z => P.eval z * scaledMellinWeight q τ d z
    AnalyticOnNhd ℂ F (closedBall o r) ∧
      ∃ G D : ℝ, 0 ≤ G ∧ 0 ≤ D ∧
        ∀ z ∈ closedBall o r, ‖F z‖ ≤ G ∧ ‖deriv F z‖ ≤ D := by
  intro F
  have hA := (cauchyRay_scaledMellinWeight_weighted_strip P 0 q τ hd hr hc).1
  have hB : AnalyticOnNhd ℂ F (closedBall o r) := by
    intro z hz
    have hz' : |z.re-o.re| ≤ r := by
      have hj := Complex.abs_re_le_norm (z-o)
      rw [Complex.sub_re] at hj
      exact hj.trans (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    simpa only [F,pow_zero,one_mul] using hA z hz'
  refine ⟨hB,?_⟩
  have hF : ContinuousOn F (closedBall o r) :=
    fun z hz => (hB z hz).continuousAt.continuousWithinAt
  have hD : ContinuousOn (deriv F) (closedBall o r) :=
    fun z hz => (hB z hz).deriv.continuousAt.continuousWithinAt
  obtain ⟨G,hG⟩ := (isCompact_closedBall o r).exists_bound_of_continuousOn hF
  obtain ⟨D,hD'⟩ := (isCompact_closedBall o r).exists_bound_of_continuousOn hD
  refine ⟨max 0 G,max 0 D,le_max_left _ _,le_max_left _ _,?_⟩
  intro z hz
  exact ⟨(hG z hz).trans (le_max_right _ _),(hD' z hz).trans (le_max_right _ _)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_numerator_bound_closedBall
