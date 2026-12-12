import Nuttall.DeficitICauchyActualRefinedMatrixPaddedTrace

/-! Identify actual physical boundary rows along a common positive
sequence without assuming ordinary limits for the ray data. The exact
signed normal points and actual native supports are unchanged. -/

noncomputable section
open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace Nuttall.DeficitI

theorem d8_ae_ordinaryTrace_along_positiveSequence
    {α X : Type*} [MeasurableSpace α] [TopologicalSpace X] {μ : Measure α}
    {F : ℝ → α → X} {g : α → X} {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (h : ∀ᵐ s ∂μ, Tendsto (fun h => F h s) (𝓝[>] (0:ℝ)) (𝓝 (g s))) :
    ∀ᵐ s ∂μ, Tendsto (fun n => F (κ n) s) atTop (𝓝 (g s)) :=
  h.mono fun s hs => hs.comp hκ

set_option maxHeartbeats 1350000 in
theorem d8StoppedArcAssemble_representedFunction_sequenceRow_padded
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (T : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E M R))
    (f : CauchyFiniteArcContourL2 (D8StoppedArcIndex E M R))
    (i : D8StoppedArcIndex E M R) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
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
      (fun n => H (Z (κ n) s)) atTop (𝓝 (g s))) →
    (A i).support.indicator g =ᵐ[volume] ((cauchyContourAssemble (T 0 τ) f).ofLp i : ℝ → ℂ) := by
  intro A ε Z hDiag hConst hRep hAnch hH hMiss hNormal
  let V (n : ℕ) (j : D8StoppedArcIndex E M R) : ℝ → ℂ :=
    (A i).support.indicator (fun s => (A j).apply (ε j:ℂ) (f.ofLp j) (Z (κ n) s))
  let P (n : ℕ) (s : ℝ) := H (Z (κ n) s)
  let D (n : ℕ) := d8StoppedArcDiagonal E M R (ε i) τ (κ n) i (f.ofLp i)
  have he : ε i = 1 ∨ ε i = -1 :=
    d8StoppedContourOrientation_sign circle kind hCircle i.1
  have hD : Tendsto D atTop (𝓝 (T 0 τ i i (f.ofLp i))) := by
    rw [hDiag 0]
    exact (d8StoppedArcDiagonal_strongLimit E M R (ε i) τ i (f.ofLp i)).comp hκ
  have hVal : ∀ᶠ n in atTop, (D n : ℝ → ℂ) =ᵐ[volume] V n i := by
    have hmem : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioi 0 := self_mem_nhdsWithin
    exact (hκ.eventually hmem).mono fun n hpos =>
      d8StoppedArcDiagonal_ae_physical E M R he hτ (Set.mem_Ioi.mp hpos) i (f.ofLp i)
  have hOff (j : D8StoppedArcIndex E M R) (hji : j ≠ i) :
      ∀ᵐ s ∂volume.restrict (A i).support,
        Tendsto (fun n => V n j s) atTop (𝓝 (T 0 τ i j (f.ofLp j) s)) := by
    have h := ((hRep j (Ne.symm hji)).tendsto_actual_offDiagonal
      (hAnch j (Ne.symm hji)) (f.ofLp j) (ε i*τ))
    rw [hConst j (Ne.symm hji)]
    filter_upwards [ae_restrict_mem (A i).support_measurable,h] with s hs gt
    simpa only [V,Z,indicator_of_mem hs,Function.comp_def] using gt.comp hκ
  have hPartition : ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ᶠ n in atTop, P n s = ∑ j, V n j s := by
    filter_upwards [ae_restrict_mem (A i).support_measurable,hMiss] with s hs hh
    refine (hκ.eventually hh).mono fun n hnot => ?_
    change H (Z (κ n) s) = _
    rw [hH _ hnot]
    simp only [V,indicator_of_mem hs]
  have hOut (j : D8StoppedArcIndex E M R) :
      ∀ᵐ s ∂(volume : Measure ℝ), s ∉ (A i).support → T 0 τ i j (f.ofLp j) s = 0 := by
    by_cases hh : i = j
    · subst j
      rw [hDiag 0]
      exact d8StoppedArcDiagonal_ae_offSupport E M R he hτ i (f.ofLp i)
    · rw [hConst j hh]
      exact ((hRep j hh) (f.ofLp j)).mono fun s hs hn =>
        hs.trans (by simp only [cauchySeparatedPhysicalApply,indicator_of_notMem hn])
  exact cauchyPiecewisePhysical_row_ae_padded (A i).support_measurable
    (i := i) (l := (atTop : Filter ℕ)) (V := V) (P := P) (T := T 0 τ) (f := f)
    ⟨⟨D,hD,hVal⟩,hOff,hPartition,hNormal⟩ hOut

end Nuttall.DeficitI
