import Nuttall.DeficitICauchyActualRefinedMatrixAssembly
import Nuttall.DeficitICauchyActualNormalRowAssembly

/-! Physical row compatibility for the literal directed matrix.
The normal trace of an actual represented analytic function, when
supplied, is the corresponding row of the assembled L² operator.
The only limit of displaced L² operators used is the true diagonal. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace Nuttall.DeficitI

theorem CauchyPhysicalNativeCells.physicalSources_ae_offdiagAnchors
    {ι : Type*} [Fintype ι] {P : ι → CauchyAnalyticSource}
    (R : ∀ p, CauchyPhysicalNativeCells (P p)) {N : Set ℂ} (hN : N.Finite)
    (hP : ∀ i j, i ≠ j → (P i).closedSource ∩ (P j).closedSource ⊆ N)
    (i j : CauchyPhysicalNativeCells.Index R) (hij : i ≠ j) :
    let A := CauchyPhysicalNativeCells.physicalSource R
    ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource := by
  intro A
  have hi := (A i).ae_closedSource_diff_finite_nodes
    (CauchyPhysicalNativeCells.contactNodes_finite R hN) ((R i.1).injective i.2)
  filter_upwards [hi] with s hs
  exact fun ht => hs.2 (CauchyPhysicalNativeCells.physicalSources_inter_subset_nodes R hP hij ⟨hs.1,ht⟩)

set_option maxHeartbeats 1250000 in
theorem d8StoppedArcAssemble_physical_normalRow
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (T : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E M R))
    (f : CauchyFiniteArcContourL2 (D8StoppedArcIndex E M R))
    (i : D8StoppedArcIndex E M R) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (g : ℝ → ℂ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let ε := fun j : D8StoppedArcIndex E M R => d8StoppedContourOrientation circle kind j.1
    (∀ h, T h τ i i = d8StoppedArcDiagonal E M R (ε i) τ h i) →
    (∀ j, i ≠ j → T 0 τ i j = T 0 0 i j) →
    (∀ j, i ≠ j → CauchyEndpointBlockRep (A i).support (A j).support
      (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 0 i j)) →
    (∀ j, i ≠ j → ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource) →
    (∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => ∑ j, (A j).apply (ε j:ℂ) (f.ofLp j)
        ((A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s))
      (𝓝[>] (0:ℝ)) (𝓝 (g s))) →
    g =ᵐ[volume.restrict (A i).support] ((cauchyContourAssemble (T 0 τ) f).ofLp i : ℝ → ℂ) := by
  intro A ε hDiag hConst hRep hAnch hNormal
  let D (h : ℝ) := d8StoppedArcDiagonal E M R (ε i) τ h i (f.ofLp i)
  have he : ε i = 1 ∨ ε i = -1 :=
    d8StoppedContourOrientation_sign circle kind hCircle i.1
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (T 0 τ i i (f.ofLp i))) := by
    rw [hDiag 0]
    exact d8StoppedArcDiagonal_strongLimit E M R (ε i) τ i (f.ofLp i)
  have hO (j : D8StoppedArcIndex E M R) (hji : j ≠ i) :
      CauchyEndpointBlockRep (A i).support (A j).support
        (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 τ i j) := by
    rw [hConst j (Ne.symm hji)]
    exact hRep j (Ne.symm hji)
  refine cauchyActualNormalRow_eq_assembled A (fun j => (ε j:ℂ)) (T 0 τ) f i
    (ε i*τ) D g hD hO (fun j hj => hAnch j (Ne.symm hj)) ?_ hNormal
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioi 0 := self_mem_nhdsWithin
  exact hh.mono fun h hpos =>
    d8StoppedArcDiagonal_ae_physical E M R he hτ (Set.mem_Ioi.mp hpos) i (f.ofLp i)

set_option maxHeartbeats 1250000 in
theorem d8StoppedArcAssemble_representedFunction_normalRow
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (T : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E M R))
    (f : CauchyFiniteArcContourL2 (D8StoppedArcIndex E M R))
    (i : D8StoppedArcIndex E M R) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (Sasm : Set ℂ) (H : ℂ → ℂ) (g : ℝ → ℂ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let ε := fun j : D8StoppedArcIndex E M R => d8StoppedContourOrientation circle kind j.1
    let Z := fun (h s : ℝ) => (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
    (∀ h, T h τ i i = d8StoppedArcDiagonal E M R (ε i) τ h i) →
    (∀ j, i ≠ j → T 0 τ i j = T 0 0 i j) →
    (∀ j, i ≠ j → CauchyEndpointBlockRep (A i).support (A j).support
      (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 0 i j)) →
    (∀ j, i ≠ j → ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource) →
    (∀ z ∉ Sasm, H z = ∑ j, (A j).apply (ε j:ℂ) (f.ofLp j) z) →
    (∀ᵐ s ∂volume.restrict (A i).support, ∀ᶠ h in 𝓝[>] (0:ℝ), Z h s ∉ Sasm) →
    (∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => H (Z h s)) (𝓝[>] (0:ℝ)) (𝓝 (g s))) →
    g =ᵐ[volume.restrict (A i).support] ((cauchyContourAssemble (T 0 τ) f).ofLp i : ℝ → ℂ) := by
  intro A ε Z hDiag hConst hRep hAnch hH hMiss hNormal
  refine d8StoppedArcAssemble_physical_normalRow E M R circle kind hCircle T f i hτ g
    hDiag hConst hRep hAnch ?_
  filter_upwards [hMiss,hNormal] with s hs hg
  exact hg.congr' (hs.mono fun h hnot => hH (Z h s) hnot)

end Nuttall.DeficitI
