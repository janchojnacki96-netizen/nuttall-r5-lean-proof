import Nuttall.DeficitICauchyGraphResidue

namespace Nuttall.DeficitI
open Complex Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section

/-- Same closed-face scope for the strips not containing the fixed target. -/
theorem. -/
theorem graphStrip_closed_face_weighted_no_pole
    {a b : ℝ} {L R l r l₂ r₂ : ℝ → ℝ} {w : ℂ} {F : ℂ → ℂ}
    (hab : a ≤ b)
    (hDL : ∀ y ∈ Icc a b, HasDerivAt L (l y) y)
    (hDR : ∀ y ∈ Icc a b, HasDerivAt R (r y) y)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hDl : ∀ y ∈ Ioo a b, HasDerivAt l (l₂ y) y)
    (hDr : ∀ y ∈ Ioo a b, HasDerivAt r (r₂ y) y)
    (hwidth : ∀ y ∈ Icc a b, L y < R y)
    (hOpen : IsOpen {z : ℂ | z.im ∈ Ioo a b ∧ z.re ∈ Ioo (L z.im) (R z.im)})
    (hContinuous : ContinuousOn F
      {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)})
    (hF : DifferentiableOn ℂ F
      {z : ℂ | z.im ∈ Ioo a b ∧ z.re ∈ Ioo (L z.im) (R z.im)})
    (hw : w ∉ {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)}) :
    let f := fun z : ℂ => F z/(z-w)
    graphHorizontal f a (L a) (R a) - graphHorizontal f b (L b) (R b) +
      graphUpward f a b R r - graphUpward f a b L l = 0 := by
  intro f
  have hL : ContinuousOn L (Icc a b) :=
    fun y hy => (hDL y hy).continuousAt.continuousWithinAt
  have hR : ContinuousOn R (Icc a b) :=
    fun y hy => (hDR y hy).continuousAt.continuousWithinAt
  have hne {z : ℂ}
      (hz : z ∈ {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)}) :
      z-w ≠ 0 := fun he => hw ((sub_eq_zero.mp he) ▸ hz)
  apply cauchyGraphStrip_physical_boundary_eq_zero f L R l r l₂ r₂ a b hab
    hL hR hl hr (fun y hy => hDL y (Ioo_subset_Icc_self hy))
    (fun y hy => hDR y (Ioo_subset_Icc_self hy)) hDl hDr _ _ hwidth
  · exact hContinuous.div (continuous_id.continuousOn.sub continuousOn_const)
      (fun _ hz => hne hz)
  · intro z hz hz'
    have H : z ∈ {z : ℂ | z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im)} :=
      ⟨Ioo_subset_Icc_self hz,Ioo_subset_Icc_self hz'⟩
    exact (hF.differentiableAt (hOpen.mem_nhds ⟨hz,hz'⟩)).div
      (differentiableAt_id.sub_const w) (hne H)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.graphStrip_closed_face_weighted_no_pole
