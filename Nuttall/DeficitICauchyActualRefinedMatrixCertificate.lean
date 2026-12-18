import Nuttall.DeficitICauchyActualRefinedMatrixAssembly

/-! Package the verified actual matrix conclusion by shared data.
The abstract index, frames, source densities and orientations are
its parameters; all six old conclusions remain projection fields. -/

noncomputable section
open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI

structure D8NativeMatrixCertificate {ι : Type*} [Fintype ι]
    (A : ι → CauchyAnalyticSource) (ε : ι → ℝ)
    (D : ℝ → ℝ → ι → CauchyArcOp) (P : ι → CauchyArcOp)
    (K : ℝ) (T : ℝ → ℝ → CauchyPaddedBlocks ι) : Prop where
  diagonal : ∀ h τ i, T h τ i i = D h τ i
  offdiag_const : ∀ h τ i j, i ≠ j → T h τ i j = T 0 0 i j
  offdiag_rep : ∀ i j, i ≠ j → CauchyEndpointBlockRep (A i).support (A j).support
    (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 0 i j)
  normBound : ∀ h τ, τ = 1 ∨ τ = -1 → ‖cauchyContourAssemble (T h τ)‖ ≤ K
  jump : cauchyContourAssemble (T 0 1) - cauchyContourAssemble (T 0 (-1)) =
    cauchyContourDiag P
  strongLimit : ∀ (τ : ℝ) (f : CauchyFiniteArcContourL2 ι), Tendsto
    (fun h => cauchyContourAssemble (T h τ) f) (𝓝[>] (0:ℝ))
    (𝓝 (cauchyContourAssemble (T 0 τ) f))

abbrev D8StoppedArcMatrixCertificate {ι : Type*} [Fintype ι]
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (K : ℝ) (T : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E M R)) :=
  D8NativeMatrixCertificate
    (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R))
    (fun i => d8StoppedContourOrientation circle kind i.1)
    (fun h τ i => d8StoppedArcDiagonal E M R (d8StoppedContourOrientation circle kind i.1) τ h i)
    (d8StoppedArcProjection E M R) K T

set_option maxHeartbeats 800000 in
theorem d8StoppedArcAssemble_physical_certificate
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
    ∃ T, D8StoppedArcMatrixCertificate E M R circle kind (C^2*B*(ρ^2)⁻¹) T := by
  intro I A ε hOff
  obtain ⟨T,hD,hC,hR,hN,hJ,hL⟩ :=
    d8StoppedArcAssemble_physical E M R circle kind hCircle hρ hB hFrame hCard hOff
  exact ⟨T,⟨hD,hC,hR,hN,hJ,hL⟩⟩

end Nuttall.DeficitI
