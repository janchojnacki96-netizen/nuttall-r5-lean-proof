import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitID10ActualOldVerticalExceptions

/-! Every label of the B face atlas is contained in the native carrier
or the expanded compact D10 target exception. Artificial labels are
not added to the native index or integral. -/
namespace Nuttall.DeficitI

open Complex Set

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000 in
theorem d8AugmentedHeightCarrier_subset_native_and_oldVerticalExceptions
    (E : Bool → CauchyLensEndpointAssemblyData) (N : D10NativeParentFamily)
    (R : D8StoppedArcRefinement N) {Lchart : Bool → ℂ → ℂ} {r S dlo dhi K C₁ b : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lchart tip) r S dlo dhi K)
    (χ : ℝ → ℝ) (Sasm : Set ℂ)
    (hCarrier : Sasm = ⋃ i, (d10StoppedSource E N R i).closedSource) :
    (⋃ t, d8AugmentedHeightParentCarrier E N R D C₁ b χ t) ⊆
      Sasm ∪ (d8ActualCompactInternalInterfaces E D C₁ b χ ∪ d8ActualShortOriginalVerticals E) := by
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  have hSector (tip : Bool) (v : Option Bool)
      (h : z∈d8InternalAiryUnitAxis (D tip)
        (actualInternalAiryDirection (actualAuxAiryDirection v)) C₁ (E tip).ρ) :
      z∈d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ := by
    cases v with
    | none => exact Or.inl (Or.inl h)
    | some bank =>
      have ho : z∈d8InternalAiryOblique (D tip) bank C₁ (E tip).ρ := by
        rw [d8InternalAiryOblique_eq_unitAxis]
        exact h
      cases bank
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)
  rcases p with i|p
  · apply Or.inl
    rw [hCarrier]
    exact mem_iUnion_of_mem i hp
  · apply Or.inr
    rcases p with _|p
    · exact Or.inl (Or.inl hp)
    · rcases p with tip|⟨tip,v⟩
      · apply Or.inr
        cases tip
        · exact Or.inl hp
        · exact Or.inr hp
      · have htip := hSector tip v hp
        apply Or.inl
        apply Or.inr
        cases tip
        · exact Or.inl htip
        · exact Or.inr htip

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8AugmentedHeightCarrier_subset_native_and_oldVerticalExceptions
