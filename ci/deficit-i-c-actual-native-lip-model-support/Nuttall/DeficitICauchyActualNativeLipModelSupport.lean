import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICauchyActualMiddleCentralCarrier
import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitICauchyLensEndpointCarrier

/-! Literal geometric transport of the quantitative B43 bounds to
the native stopped support. The endpoint and middle physical
contours are not selected again, and no trace is inferred. -/

noncomputable section

namespace Nuttall.DeficitI

open Set MeasureTheory
open LensCommonCollar LensActualEndpointSupport LensHorizontalOverlap
open LensPhysicalOrientation LensEndpointAngles

set_option autoImplicit false

theorem d8StoppedArc_point_mem_parent_closedSource
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement N)
    (i : D8StoppedArcIndex E N R) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R) i
    ∀ᵐ s ∂volume.restrict A.support,
      A.point s ∈ (d8StoppedContourSource E N i.1).closedSource := by
  intro A
  filter_upwards [ae_restrict_mem A.support_measurable] with s hs
  exact ((d8StoppedArcParents E N R i.1).source_subset_parent i.2)
    (show A.point s ∈ A.closedSource from subset_closure ⟨s,hs,rfl⟩)

/-- Relabel the *same* native original-height point, not a
sample point on a newly chosen graph. -/
theorem d8StoppedArc_middle_native_point_in_joined
    (E : Bool → CauchyLensEndpointAssemblyData)
    {N : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : D8StoppedArcRefinement N) (bank : Bool) (j : Option Bool)
    {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU : ℝ} {jL jU : Bool}
    {gL c gU : ℝ → ℝ} {l r u v : ℝ}
    (J : D8LipMiddleData gL c gU l r u v)
    (H : D8StoppedLipLabelCarriers (N bank) ZL ZU ρ c₁ C₁ stopL stopU jL jU gL c gU l r u v)
    (k : Fin (d8StoppedArcParents E N R (.inr (bank,.inr j))).count) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
      ⟨.inr (bank,.inr j),k⟩
    ∀ᵐ s ∂volume.restrict A.support,
      A.point s ∈ graphPoint (d8LipMiddleAbscissa r u gL c gU) '' Icc l v := by
  intro A
  have hA := d8StoppedArc_point_mem_parent_closedSource E N R ⟨.inr (bank,.inr j),k⟩
  filter_upwards [hA] with s hs
  exact d8ActualMiddleLabel_closedSource_subset_joined J H j hs

/-- Exact turn/parallel original labels, restricted from the same
closed model support that starts on that bank's actual circle exit. -/
theorem d8StoppedLipLabelCarriers_radial_subset_modelSupport
    {N : D8StoppedLipParent → CauchyAnalyticSource}
    {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU rExitL rExitU rEnd : ℝ} {jL jU : Bool}
    {gL c gU : ℝ → ℝ} {l r u v : ℝ}
    (H : D8StoppedLipLabelCarriers N ZL ZU ρ c₁ C₁ stopL stopU jL jU gL c gU l r u v)
    (hStopL : stopL ≤ rEnd) (hStopU : stopU ≤ rEnd) (tip par : Bool) :
    (N (.inl (tip,par))).closedSource ⊆
      (if tip then ZU else ZL) ''
        modelSupport ρ c₁ C₁ (if tip then rExitU else rExitL) rEnd (if tip then jU else jL) := by
  cases tip <;> cases par
  · rw [H.lowerTurn]
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,Or.inl (Or.inr hw),rfl⟩
  · rw [H.lowerParallel]
    intro z hz
    obtain ⟨w,⟨t,ht,rfl⟩,rfl⟩ := hz
    exact ⟨_,Or.inr ⟨t,⟨ht.1,ht.2.trans hStopL⟩,rfl⟩,rfl⟩
  · rw [H.upperTurn]
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,Or.inl (Or.inr hw),rfl⟩
  · rw [H.upperParallel]
    intro z hz
    obtain ⟨w,⟨t,ht,rfl⟩,rfl⟩ := hz
    exact ⟨_,Or.inr ⟨t,⟨ht.1,ht.2.trans hStopU⟩,rfl⟩,rfl⟩

/-- The original native turn/parallel child retains its parent's point
and is in the very same three-piece support used for endpoint damping. -/
theorem d8StoppedArc_radial_native_point_in_modelSupport
    (E : Bool → CauchyLensEndpointAssemblyData)
    {N : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : D8StoppedArcRefinement N) (bank tip par : Bool)
    {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU rExitL rExitU rEnd : ℝ} {jL jU : Bool}
    {gL c gU : ℝ → ℝ} {l r u v : ℝ}
    (H : D8StoppedLipLabelCarriers (N bank) ZL ZU ρ c₁ C₁ stopL stopU jL jU gL c gU l r u v)
    (hStopL : stopL ≤ rEnd) (hStopU : stopU ≤ rEnd)
    (k : Fin (d8StoppedArcParents E N R (.inr (bank,.inl (tip,par)))).count) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
      ⟨.inr (bank,.inl (tip,par)),k⟩
    ∀ᵐ s ∂volume.restrict A.support,
      A.point s ∈ (if tip then ZU else ZL) ''
        modelSupport ρ c₁ C₁ (if tip then rExitU else rExitL) rEnd (if tip then jU else jL) := by
  intro A
  have hA := d8StoppedArc_point_mem_parent_closedSource E N R ⟨.inr (bank,.inl (tip,par)),k⟩
  filter_upwards [hA] with s hs
  exact d8StoppedLipLabelCarriers_radial_subset_modelSupport H hStopL hStopU tip par hs

/-- The exact native collar uses the same first exit and same upper
ray parameter as the D7/C44 chart, with no relabelled radial length. -/
theorem d8StoppedArc_collar_native_point_in_modelSupport
    (E : Bool → CauchyLensEndpointAssemblyData)
    {N : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : D8StoppedArcRefinement N) (tip j : Bool)
    {Z : ℂ → ℂ} {ρ c₁ C₁ rExit rEnd : ℝ}
    (hRay : ∀ t, (E tip).chart.point j t=Z (lensRay j t))
    (hStart : ((E tip).collar j).start=rExit) (hStop : ((E tip).collar j).stop=C₁*ρ)
    (k : Fin (d8StoppedArcParents E N R (.inl (tip,.inr (some j)))).count) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
      ⟨.inl (tip,.inr (some j)),k⟩
    ∀ᵐ s ∂volume.restrict A.support, A.point s ∈ Z '' modelSupport ρ c₁ C₁ rExit rEnd j := by
  intro A
  have hA := d8StoppedArc_point_mem_parent_closedSource E N R ⟨.inl (tip,.inr (some j)),k⟩
  filter_upwards [hA] with s hs
  change A.point s ∈ ((E tip).analyticSource (.inr (some j))).closedSource at hs
  rw [(E tip).collar_closedSource j,hStart,hStop] at hs
  obtain ⟨t,ht,hEq⟩ := hs
  exact ⟨lensRay j t,Or.inl (Or.inl ⟨t,ht,rfl⟩),(hRay t).symm.trans hEq⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8StoppedArc_point_mem_parent_closedSource
#print axioms Nuttall.DeficitI.d8StoppedArc_middle_native_point_in_joined
#print axioms Nuttall.DeficitI.d8StoppedLipLabelCarriers_radial_subset_modelSupport
#print axioms Nuttall.DeficitI.d8StoppedArc_radial_native_point_in_modelSupport
#print axioms Nuttall.DeficitI.d8StoppedArc_collar_native_point_in_modelSupport
