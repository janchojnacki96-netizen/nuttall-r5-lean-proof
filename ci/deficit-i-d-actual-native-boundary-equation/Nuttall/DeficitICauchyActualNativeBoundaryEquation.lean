import Nuttall.DeficitICauchyActualRefinedMatrixPaddedTrace
import Nuttall.DeficitICauchyBoundaryEquation

/-! The homogeneous physical boundary equation on the actual directed
native Cauchy matrix, with true arclength support. Supply the actual
analytic representation, signed traces, and pointwise jump relation;
no additional matrix pair, strong-limit, or padding condition is
introduced at this step. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace Nuttall.DeficitI

set_option maxHeartbeats 1700000 in
theorem d8StoppedArcAssemble_representedRow_boundaryEquation
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (T : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E M R))
    (g : D8TraceRows (D8StoppedArcIndex E M R) (Fin 2))
    (Sasm : Set ℂ) (H : ℂ → D8Row)
    (Hplus Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let ε := fun j : D8StoppedArcIndex E M R => d8StoppedContourOrientation circle kind j.1
    let Z := fun (τ h : ℝ) (i : D8StoppedArcIndex E M R) (s : ℝ) =>
      (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
    (∀ h τ i, T h τ i i = d8StoppedArcDiagonal E M R (ε i) τ h i) →
    (∀ h τ i j, i ≠ j → T h τ i j = T 0 0 i j) →
    (∀ i j, i ≠ j → CauchyEndpointBlockRep (A i).support (A j).support
      (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 0 i j)) →
    (∀ i j, i ≠ j → ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support, ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      ∀ᶠ h in 𝓝[>] (0:ℝ), Z τ h i s ∉ Sasm) →
    (∀ k z, z ∉ Sasm → (H z).ofLp k =
      ∑ j, (A j).apply (ε j:ℂ) ((d8TraceRowCoordinate g k).ofLp j) z) →
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => (H (Z 1 h i s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Hplus i s).ofLp k))) →
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => (H (Z (-1) h i s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Hminus i s).ofLp k))) →
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ (A i).support →
      Hplus i s = d8RowMul (Hminus i s) (1+Δ i s)) →
    (∀ i k, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ (A i).support →
      ((d8TraceRowCoordinate g k).ofLp i) s = 0) →
    ∃ h, h = d8TraceRowAssemble (T 0 (-1)) g ∧
      (∀ i, (A i).support.indicator (Hminus i) =ᵐ[volume] (h.ofLp i : ℝ → D8Row)) ∧
      (∀ i, (g.ofLp i : ℝ → D8Row) =ᵐ[volume] fun s => d8RowMul (h.ofLp i s) (Δ i s)) := by
  intro A ε Z hDiag hConst hRep hAnch hMiss hH hP hM hJump hSupported
  have hSide (i : D8StoppedArcIndex E M R) (τ : ℝ) (ht : τ = 1 ∨ τ = -1) :
      ∀ᵐ s ∂volume.restrict (A i).support, ∀ᶠ h in 𝓝[>] (0:ℝ), Z τ h i s ∉ Sasm :=
    (hMiss i).mono fun s hs => hs τ ht
  have hPlus (i : D8StoppedArcIndex E M R) (k : Fin 2) :
      (A i).support.indicator (fun s => (Hplus i s).ofLp k) =ᵐ[volume]
        ((cauchyContourAssemble (T 0 1) (d8TraceRowCoordinate g k)).ofLp i : ℝ → ℂ) :=
    d8StoppedArcAssemble_representedFunction_normalRow_padded E M R circle kind hCircle T
      (d8TraceRowCoordinate g k) i (Or.inl rfl) Sasm (fun z => (H z).ofLp k) (fun s => (Hplus i s).ofLp k)
      (fun h => hDiag h 1 i) (fun j hj => hConst 0 1 i j hj) (hRep i) (hAnch i)
      (hH k) (hSide i 1 (Or.inl rfl)) (hP i k)
  have hMinus (i : D8StoppedArcIndex E M R) (k : Fin 2) :
      (A i).support.indicator (fun s => (Hminus i s).ofLp k) =ᵐ[volume]
        ((cauchyContourAssemble (T 0 (-1)) (d8TraceRowCoordinate g k)).ofLp i : ℝ → ℂ) :=
    d8StoppedArcAssemble_representedFunction_normalRow_padded E M R circle kind hCircle T
      (d8TraceRowCoordinate g k) i (Or.inr rfl) Sasm (fun z => (H z).ofLp k) (fun s => (Hminus i s).ofLp k)
      (fun h => hDiag h (-1) i) (fun j hj => hConst 0 (-1) i j hj) (hRep i) (hAnch i)
      (hH k) (hSide i (-1) (Or.inr rfl)) (hM i k)
  have hD (i : D8StoppedArcIndex E M R) :
      T 0 1 i i - T 0 (-1) i i = d8StoppedArcProjection E M R i := by
    rw [hDiag 0 1 i,hDiag 0 (-1) i]
    exact d8StoppedArcDiagonal_jump E M R
      (d8StoppedContourOrientation_sign circle kind hCircle i.1) i
  have hO (i j : D8StoppedArcIndex E M R) (hij : i ≠ j) : T 0 1 i j = T 0 (-1) i j :=
    (hConst 0 1 i j hij).trans (hConst 0 (-1) i j hij).symm
  exact d8RepresentedRow_boundary_equation (T 0 1) (T 0 (-1)) (d8StoppedArcProjection E M R)
    g (fun i => (A i).support) Hplus Hminus Δ hPlus hMinus hJump hD hO
    (fun i k => d8StoppedArcProjection_fix_of_ae_offSupport E M R i
      ((d8TraceRowCoordinate g k).ofLp i) (hSupported i k))

end Nuttall.DeficitI
