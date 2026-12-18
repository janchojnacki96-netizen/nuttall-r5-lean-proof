import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI CurvedRoot LensCommonCollar TruncatedDeformation LowerEndpointGraph
noncomputable section
set_option autoImplicit false

/-- All auxiliary contact heights are already in the *same* enlarged
calendar. Circle contacts use exact coverage by the native cell sources. -/
theorem firstMode_square_auxiliary_contacts_from_same_calendar
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    {F : Bool → ℂ → ℂ} {r S dl dh K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (F tip)
      (r tip) (S tip) (dl tip) (dh tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ → ℝ) (marks : Set ℝ) :
    let Carrier := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    let Ax := fun (tip : Bool) (bank : Option Bool) =>
      d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (actualAuxAiryDirection bank))
        C₁ (E tip).ρ
    (∀ i j, i ≠ j → ∀ z ∈ Carrier i ∩ Carrier j, z.im ∈ marks) →
    (∀ tip z, z ∈ curvedCut b χ → ‖z-(E tip).chart.tip‖ = (E tip).ρ → z.im ∈ marks) ∧
    (∀ tip bank z, z ∈ Ax tip bank → ‖z-(E tip).chart.tip‖ = (E tip).ρ → z.im ∈ marks) ∧
    (∀ tip bank z, z ∈ Ax tip bank → z ∈ curvedCut b χ → z.im ∈ marks) ∧
    (∀ tip bank e z, z ∈ Ax tip bank → z ∈ actualOriginalVerticalDiskPiece E e → z.im ∈ marks) := by
  intro Carrier Ax hContact
  have circ (tip : Bool) (z : ℂ) (hz : ‖z-(E tip).chart.tip‖ = (E tip).ρ) :
      ∃ j : D8StoppedArcIndex E M R, z ∈ Carrier (Sum.inl j) := by
    have hh : z ∈ ⋃ i : Fin 24, ((E tip).analyticSource (Sum.inl i)).closedSource := by
      rw [(E tip).circle_closedSources]
      exact hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    let p : (Bool × (Fin 24 ⊕ Option Bool)) ⊕ (Bool × D8StoppedLipParent) :=
      Sum.inl (tip,Sum.inl i)
    have hC := (d8StoppedArcParents E M R p).carrier
    have hMem : z ∈ ⋃ j, ((d8StoppedArcParents E M R p).source j).closedSource := by
      rw [hC]
      exact hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hMem
    exact ⟨⟨p,j⟩,hj⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro tip z hz hCirc
    obtain ⟨j,hj⟩ := circ tip z hCirc
    exact hContact (Sum.inl j) (Sum.inr none) (by simp) z ⟨hj,hz⟩
  · intro tip bank z hz hCirc
    obtain ⟨j,hj⟩ := circ tip z hCirc
    exact hContact (Sum.inl j) (Sum.inr (some (Sum.inr (tip,bank)))) (by simp) z ⟨hj,hz⟩
  · intro tip bank z hz hK
    exact hContact (Sum.inr (some (Sum.inr (tip,bank)))) (Sum.inr none) (by simp) z ⟨hz,hK⟩
  · intro tip bank e z hz hV
    exact hContact (Sum.inr (some (Sum.inr (tip,bank)))) (Sum.inr (some (Sum.inl e))) (by simp) z ⟨hz,hV⟩

end
end Nuttall.DeficitII
