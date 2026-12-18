import Nuttall.DeficitICauchyActualRefinedDiagonalFamily

/-! Assemble the actual directed native Cauchy matrix once the
quantitative physical off-diagonal blocks have been supplied on
those same labels. Norms come from both the true block cap and
the actual dependent cell count. Only the diagonal is displaced
in the auxiliary strongly converging matrix. Its off-diagonal
entries remain the unshifted blocks, and actual off-diagonal normal
traces are identified separately by physical source holomorphy. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem d8StoppedArcAssemble_physical
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    {B C ρ : ℝ} (hρ : 0 < ρ) (hB : 4 ≤ B) (hFrame : ∀ tip, (E tip).cap ≤ B)
    (hCard : (Fintype.card (D8StoppedArcIndex E M R) : ℝ) ≤ C/ρ) :
    let I := D8StoppedArcIndex E M R
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let ε := fun i : I => d8StoppedContourOrientation circle kind i.1
    (∀ i j : I, i ≠ j → ∃ U : CauchyArcOp, ‖U‖ ≤ B ∧
      CauchyEndpointBlockRep (A i).support (A j).support
        (A i).point (A j).point (A j).tangent (ε j:ℂ) U) →
    ∃ T : ℝ → ℝ → CauchyPaddedBlocks I,
      (∀ h τ i, T h τ i i = d8StoppedArcDiagonal E M R (ε i) τ h i) ∧
      (∀ h τ i j, i ≠ j → T h τ i j = T 0 0 i j) ∧
      (∀ i j, i ≠ j → CauchyEndpointBlockRep (A i).support (A j).support
        (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 0 i j)) ∧
      (∀ h τ, τ = 1 ∨ τ = -1 → ‖cauchyContourAssemble (T h τ)‖ ≤ C^2*B*(ρ^2)⁻¹) ∧
      (cauchyContourAssemble (T 0 1)-cauchyContourAssemble (T 0 (-1)) =
        cauchyContourDiag (d8StoppedArcProjection E M R)) ∧
      (∀ (τ : ℝ) (f : CauchyFiniteArcContourL2 I), Tendsto
        (fun h => cauchyContourAssemble (T h τ) f) (𝓝[>] (0:ℝ))
        (𝓝 (cauchyContourAssemble (T 0 τ) f))) := by
  classical
  intro I A ε hOff
  have hε (i : I) : ε i = 1 ∨ ε i = -1 :=
    d8StoppedContourOrientation_sign circle kind hCircle i.1
  let T (h τ : ℝ) (i j : I) : CauchyArcOp :=
    if h' : i = j then d8StoppedArcDiagonal E M R (ε i) τ h i else (hOff i j h').choose
  have hDiag (h τ : ℝ) (i : I) : T h τ i i = d8StoppedArcDiagonal E M R (ε i) τ h i := by
    simp only [T,dite_eq_left rfl]
  have hConst (h τ : ℝ) (i j : I) (hij : i ≠ j) : T h τ i j = T 0 0 i j := by
    simp only [T,dif_neg hij]
  have hRep (i j : I) (hij : i ≠ j) : CauchyEndpointBlockRep (A i).support (A j).support
      (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 0 i j) := by
    simpa only [T,dif_neg hij] using (hOff i j hij).choose_spec.2
  have hNorm (h τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (i j : I) : ‖T h τ i j‖ ≤ B := by
    by_cases hij : i = j
    · subst j
      rw [hDiag]
      exact d8StoppedArcDiagonal_norm_le E M R (hε i) hτ hFrame hB h i
    · simpa only [T,dif_neg hij] using (hOff i j hij).choose_spec.1
  refine ⟨T,hDiag,hConst,hRep,?_,?_,?_⟩
  · intro h τ hτ
    exact cauchyContourAssemble_norm_le_scale (T h τ) hρ (by linarith only [hB]) hCard (hNorm h τ hτ)
  · apply cauchyContourAssemble_jump (J := d8StoppedArcProjection E M R)
    · intro i
      simp only [hDiag]
      exact d8StoppedArcDiagonal_jump E M R (hε i) i
    · intro i j hij
      exact (hConst 0 1 i j hij).trans (hConst 0 (-1) i j hij).symm
  · intro τ f
    refine cauchyContourAssemble_strongLimit (fun h => T h τ) (T 0 τ) ?_ f
    intro i j x
    by_cases hij : i = j
    · subst j
      simpa only [hDiag] using d8StoppedArcDiagonal_strongLimit E M R (ε i) τ i x
    · simpa only [T,dif_neg hij] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (hOff i j hij).choose x)
          (𝓝[>] (0:ℝ)) (𝓝 ((hOff i j hij).choose x)))

end Nuttall.DeficitI
