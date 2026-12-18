import Nuttall.DeficitID10ActualNativeLipCompactRightBound

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar RightStripBoundary
noncomputable section
set_option autoImplicit false

/-- All literal native lip pieces lie strictly between the four
walls of every sufficiently large square, with one eventual event
for both banks and all their dependent arc indices. -/
theorem firstMode_actual_native_lips_eventually_inside_square
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count par circle)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hDepth : Q.V*Q.S ≤ par 1) :
    let G := J.contour
    ∀ᶠ T : ℝ in atTop, ∀ (right : Bool) (k : D8StoppedLipParent)
      (i : Fin (G.R right k).cells.count),
      let j : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,k),i⟩
      ∀ z ∈ (d10StoppedSource G.E G.N G.R j).closedSource,
        z.im ∈ Ioo (-T) T ∧ z.re ∈ Ioo (-T) T := by
  intro G
  have hc := (J.lip_isCompact_and_common_right_bound hρ hSmall hDepth).1
  obtain ⟨B,hB⟩ := (((hc false).union (hc true)).image continuous_norm).bddAbove
  filter_upwards [eventually_gt_atTop B] with T hT
  intro right k i j z hz
  have hParent : z ∈ (G.N right k).closedSource :=
    (G.R right k).cells.source_subset_parent i hz
  have hLip : z ∈ G.Lip right := by
    change z ∈ J.Lip right
    rw [J.lip_eq]
    exact Or.inr (mem_iUnion_of_mem k hParent)
  have hUnion : z ∈ G.Lip false ∪ G.Lip true := by
    cases right
    · exact Or.inl hLip
    · exact Or.inr hLip
  have hNorm : ‖z‖ ≤ B := hB ⟨z,hUnion,rfl⟩
  have hI := (abs_le.mp (Complex.abs_im_le_norm z))
  have hR := (abs_le.mp (Complex.abs_re_le_norm z))
  exact ⟨⟨by linarith only [hI.1,hNorm,hT],by linarith only [hI.2,hNorm,hT]⟩,
    ⟨by linarith only [hR.1,hNorm,hT],by linarith only [hR.2,hNorm,hT]⟩⟩

end
end Nuttall.DeficitII
