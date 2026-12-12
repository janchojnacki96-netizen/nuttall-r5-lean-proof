import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICauchyActualStoppedLipSources

namespace Nuttall.DeficitI
open Complex Set
noncomputable section

/-- All native D9 cell endpoints, keeping one dependent index per
true source. A genuine exterior ray contributes only its entry at 0;
it receives no fictitious endpoint at infinity. -/
def d8StoppedNativeHeightEndpoint {ι : Type*}
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) : ℝ :=
  match j.1 with
  | Sum.inl (tip, Sum.inl i) => (E tip).cellLen i
  | Sum.inl (tip, Sum.inr (some k)) => ((E tip).collar k).len
  | Sum.inl (_, Sum.inr none) => 0
  | Sum.inr (bank, k) => (R bank k).length

/-- The finite physical height schedule for the actual, unchanged
E/M/R native sources. Auxiliary cut contacts are included as node
heights only, never as D9 operator indices. Genuine stationary levels
are supplied by the local geometric leaves, classified by native
cell; their own arclength orientation is unchanged. -/
theorem actual_stopped_native_unified_height_events
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool→ℝ) (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    {N NK : Set ℂ} (hN : N.Finite) (hNK : NK.Finite) {extra : Set ℝ} (hExtra : extra.Finite)
    (S : D8StoppedArcIndex E M R→Set ℝ) (hS : ∀ j, (S j).Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let ε := fun j : D8StoppedArcIndex E M R =>
      d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) j.1
    let endpt := d8StoppedNativeHeightEndpoint E M R
    let Nodes := CauchyPhysicalNativeCells.contactNodes RR N
    let Levels := extra ∪ (Complex.im '' (Nodes∪NK)) ∪
      (range (fun j => ((A j).point 0).im) ∪ range (fun j => ((A j).point (endpt j)).im)) ∪
      (range (fun tip : Bool => ((E tip).outRay 0).im) ∪ ⋃ j, S j)
    Levels.Finite ∧
    (∀ j, ((A j).point 0).im∈Levels ∧ ((A j).point (endpt j)).im∈Levels ∧
      (ε j=1 ∨ ε j= -1) ∧ S j⊆Levels) ∧
    (∀ tip : Bool, ((E tip).outRay 0).im∈Levels) ∧
    (∀ z∈Nodes∪NK, z.im∈Levels) ∧ extra⊆Levels := by
  intro RR A ε endpt Nodes Levels
  have hC : Nodes.Finite := CauchyPhysicalNativeCells.contactNodes_finite RR hN
  have hStart : (range (fun j => ((A j).point 0).im)).Finite := finite_range _
  have hEnd : (range (fun j => ((A j).point (endpt j)).im)).Finite := finite_range _
  have hRay : (range (fun tip : Bool => ((E tip).outRay 0).im)).Finite := finite_range _
  have hStat : (⋃ j, S j).Finite := finite_iUnion hS
  refine ⟨((hExtra.union ((hC.union hNK).image Complex.im)).union
    (hStart.union hEnd)).union (hRay.union hStat),?_,?_,?_,?_⟩
  · intro j
    exact ⟨Or.inl (Or.inr (Or.inl ⟨j,rfl⟩)),
      Or.inl (Or.inr (Or.inr ⟨j,rfl⟩)),
      d8StoppedContourOrientation_sign circle _ hCircle j.1,
      fun y hy => Or.inr (Or.inr (mem_iUnion_of_mem j hy))⟩
  · intro tip
    exact Or.inr (Or.inl ⟨tip,rfl⟩)
  · intro z hz
    exact Or.inl (Or.inl (Or.inr ⟨z,hz,rfl⟩))
  · intro y hy
    exact Or.inl (Or.inl (Or.inl hy))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_unified_height_events
