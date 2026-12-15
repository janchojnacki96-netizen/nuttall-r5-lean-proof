import Nuttall.DeficitIIFirstModeNativeMiddleNonstationary
import Nuttall.DeficitICauchyActualNativeRefinementConstructors

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
noncomputable section

/-- An interior of an unchanged native child stays strictly inside its
parent's original arclength interval. The true child tangent is the
parent tangent at the translated index. -/
theorem firstMode_native_child_interior_coord
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m s : ℝ}
    (W : CauchyNativeParentArcCell A γ v L a κ m)
    (hs : s ∈ Ioo 0 m) :
    a+s ∈ Ioo 0 L ∧ A.tangent s = v (a+s) := by
  obtain ⟨ha, hm⟩ := W.boundedParameterInterval
  have hs' : s ∈ A.support := W.support.symm ▸ Ioo_subset_Icc_self hs
  exact ⟨⟨by linarith only [ha,hs.1],by linarith only [hm,hs.2]⟩, W.tangent hs'⟩

/-- Stationary heights of a literal middle child are among its two
endpoint heights. Its parent graph budget uses original arclength;
no derivative or monotonicity of the support indicator is assumed. -/
theorem firstMode_native_middle_child_stationary_endpoint
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {g : ℝ → ℝ}
    {L b c V a κ m s : ℝ}
    (W : CauchyNativeParentArcCell A γ v L a κ m)
    (H : CauchyPhysicalGraphHeightBudget γ g L b c V)
    (hDerivative : ∀ t ∈ Ioo 0 L, HasDerivAt γ (v t) t)
    (hs : s ∈ A.support) (hZero : (A.tangent s).im = 0) :
    (A.point s).im ∈ ({(A.point 0).im,(A.point m).im} : Set ℝ) := by
  have hsC : s ∈ Icc 0 m := W.support ▸ hs
  rcases hsC.1.eq_or_lt with h0 | h0
  · subst s
    simp
  rcases hsC.2.eq_or_lt with hm | hm
  · subst s
    simp
  obtain ⟨hParam,hTan⟩ := firstMode_native_child_interior_coord W ⟨h0,hm⟩
  have hp := hDerivative (a+s) hParam
  have hIm : HasDerivAt (fun t => (γ t).im) (v (a+s)).im (a+s) := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (a+s) hp
  have hPos := firstMode_native_middle_graph_height_derivative_pos H hParam hIm
  rw [hTan] at hZero
  exact (hPos.ne' hZero).elim

end
end Nuttall.DeficitII
