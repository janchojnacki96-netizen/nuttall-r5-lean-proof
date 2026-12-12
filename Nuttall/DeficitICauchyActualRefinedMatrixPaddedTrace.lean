import Nuttall.DeficitICauchyActualRefinedMatrixTrace

/-! The actual boundary rows are zero outside their true native source
supports. At zero normal offset this follows by the diagonal strong
limit, not by interchanging a singular integral with the limit. -/

noncomputable section
open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace Nuttall.DeficitI

theorem d8StoppedArcProjection_fix_of_ae_offSupport
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (i : D8StoppedArcIndex E M R) (f : CauchyArcL2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i
    (∀ᵐ s ∂(volume : Measure ℝ), s ∉ A.support → f s = 0) →
    d8StoppedArcProjection E M R i f = f := by
  intro A hout
  apply Lp.ext
  filter_upwards [d8StoppedArcProjection_ae E M R i f,hout] with s h hs
  by_cases hm : s ∈ A.support
  · exact h.trans (indicator_of_mem hm _)
  · exact h.trans ((indicator_of_notMem hm _).trans (hs hm).symm)

theorem d8StoppedArcDiagonal_ae_offSupport
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ε τ : ℝ} (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1)
    (i : D8StoppedArcIndex E M R) (f : CauchyArcL2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i
    ∀ᵐ s ∂(volume : Measure ℝ), s ∉ A.support → d8StoppedArcDiagonal E M R ε τ 0 i f s = 0 := by
  intro A
  let D := fun h => d8StoppedArcDiagonal E M R ε τ h i f
  let P := d8StoppedArcProjection E M R i
  have hd : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (D 0)) :=
    d8StoppedArcDiagonal_strongLimit E M R ε τ i f
  have hmem : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioi 0 := self_mem_nhdsWithin
  have hpres : (fun h => D h) =ᶠ[𝓝[>] (0:ℝ)] fun h => P (D h) := by
    apply hmem.mono
    intro h hh
    symm
    exact d8StoppedArcProjection_fix_of_ae_offSupport E M R i (D h)
      ((d8StoppedArcDiagonal_ae_physical E M R hε hτ (Set.mem_Ioi.mp hh) i f).mono
        fun s hs hn => hs.trans (indicator_of_notMem hn _))
  have hp : Tendsto (fun h => P (D h)) (𝓝[>] (0:ℝ)) (𝓝 (P (D 0))) :=
    (P.continuous.tendsto (D 0)).comp hd
  have hfix : P (D 0) = D 0 := (tendsto_nhds_unique (hd.congr' hpres) hp).symm
  have hAE := d8StoppedArcProjection_ae E M R i (D 0)
  change (P (D 0) : ℝ → ℂ) =ᵐ[volume] A.support.indicator (D 0 : ℝ → ℂ) at hAE
  rw [hfix] at hAE
  exact hAE.mono fun s hs hn => hs.trans (indicator_of_notMem hn _)

set_option maxHeartbeats 1250000 in
theorem d8StoppedArcAssemble_representedFunction_normalRow_padded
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
    (A i).support.indicator g =ᵐ[volume] ((cauchyContourAssemble (T 0 τ) f).ofLp i : ℝ → ℂ) := by
  intro A ε Z hDiag hConst hRep hAnch hH hMiss hNormal
  have hin := (ae_restrict_iff' (A i).support_measurable).1
    (d8StoppedArcAssemble_representedFunction_normalRow E M R circle kind hCircle T f i
      hτ Sasm H g hDiag hConst hRep hAnch hH hMiss hNormal)
  have hout (j : D8StoppedArcIndex E M R) :
      ∀ᵐ s ∂(volume : Measure ℝ), s ∉ (A i).support → T 0 τ i j (f.ofLp j) s = 0 := by
    by_cases hh : i = j
    · subst j
      rw [hDiag 0]
      exact d8StoppedArcDiagonal_ae_offSupport E M R
        (d8StoppedContourOrientation_sign circle kind hCircle i.1) hτ i (f.ofLp i)
    · rw [hConst j hh]
      exact ((hRep j hh) (f.ofLp j)).mono fun s hs hn =>
        hs.trans (by simp only [cauchySeparatedPhysicalApply,indicator_of_notMem hn])
  filter_upwards [hin,cauchyPiecewiseAssemble_row_supported (T 0 τ) f i (A i).support hout]
    with s hs hi
  by_cases hm : s ∈ (A i).support
  · rw [indicator_of_mem hm]
    exact hs hm
  · rw [indicator_of_notMem hm]
    exact (hi hm).symm

end Nuttall.DeficitI
