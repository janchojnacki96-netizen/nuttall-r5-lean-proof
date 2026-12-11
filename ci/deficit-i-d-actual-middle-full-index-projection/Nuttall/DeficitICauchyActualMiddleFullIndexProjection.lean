import Nuttall.DeficitICauchyActualMiddleIndexedDispatchInstantiation
import Nuttall.DeficitICauchyActualNativeChildCarrierReceipts

/-! Embed the actual six-middle indexed blocks into the identical
full directed contour index. A closed carrier claim is inherited
from the literal H/R parent enumeration, not from a second chart. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensHorizontalOverlap
noncomputable section
namespace Nuttall.DeficitI

def D8MiddleNativeIndex.toPhysical
    (E : Bool → CauchyLensEndpointAssemblyData)
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j))
    (i : D8MiddleNativeIndex R) :
    CauchyPhysicalNativeCells.Index
      (CauchyPhysicalNativeCells.stoppedContourParents E M (fun bank j => (R bank j).cells)) :=
  ⟨.inr (i.1.1,.inr i.1.2),i.2⟩

def D8MiddleNativeIndex.ofPhysical?
    (E : Bool → CauchyLensEndpointAssemblyData)
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) :
    CauchyPhysicalNativeCells.Index
      (CauchyPhysicalNativeCells.stoppedContourParents E M (fun bank j => (R bank j).cells)) →
    Option (D8MiddleNativeIndex R)
  | ⟨.inl _,_⟩ => none
  | ⟨.inr (_,.inl _),_⟩ => none
  | ⟨.inr (bank,.inr j),i⟩ => some ⟨(bank,j),i⟩

theorem D8MiddleNativeIndex.toPhysical_injective
    (E : Bool → CauchyLensEndpointAssemblyData)
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) :
    Function.Injective (D8MiddleNativeIndex.toPhysical E R) := by
  intro i j h
  exact Option.some.inj (congrArg (D8MiddleNativeIndex.ofPhysical? E R) h)

@[simp] theorem d8PhysicalSource_middleIndex
    (E : Bool → CauchyLensEndpointAssemblyData)
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) (i : D8MiddleNativeIndex R) :
    CauchyPhysicalNativeCells.physicalSource
      (CauchyPhysicalNativeCells.stoppedContourParents E M (fun bank j => (R bank j).cells))
      (D8MiddleNativeIndex.toPhysical E R i) = d8MiddleNativeSource R i := rfl

theorem d8MiddleNativeSource_closed_subset_labeledGraph
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j))
    {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ : ℝ} {stopL stopU : Bool → ℝ} {jL jU : Bool → Bool}
    {gL gC gU : Bool → ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (H : ∀ bank, D8StoppedLipLabelCarriers (M bank) ZL ZU ρ c₁ C₁ (stopL bank) (stopU bank)
      (jL bank) (jU bank) (gL bank) (gC bank) (gU bank) lL rL u₀ u₁)
    (i : D8MiddleNativeIndex R) :
    (d8MiddleNativeSource R i).closedSource ⊆
      graphPoint (d8MiddleGraphFn (gL i.1.1) (gC i.1.1) (gU i.1.1) i.1.2) ''
        Icc (d8MiddleLower lL rL u₀ i.1.2) (d8MiddleUpper rL u₀ u₁ i.1.2) := by
  obtain ⟨⟨bank,k⟩,i⟩ := i
  obtain ⟨_,_,_,_,hL,hC,hU⟩ := (H bank).nativeLetterSupports (fun j => (R bank j).cells)
  rcases k with _|(_|_)
  · exact hC i
  · exact hL i
  · exact hU i

end Nuttall.DeficitI
