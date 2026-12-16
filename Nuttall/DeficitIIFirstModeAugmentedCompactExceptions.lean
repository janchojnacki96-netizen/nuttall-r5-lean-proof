import Nuttall.DeficitID10ActualAugmentedCarrierSubset

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI CurvedRoot CurvedGraphComplement
noncomputable section

/-- Exceptional sets on the same physical stop, with different
inverse-chart scales at the two endpoints. -/
def firstModeAugmentedExceptions
    (E : Bool → CauchyLensEndpointAssemblyData)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ → ℝ) : Set ℂ :=
  (curvedCut b χ ∪
    (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
      d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)) ∪
      d8ActualShortOriginalVerticals E

theorem firstModeAugmentedExceptions_isClosed
    (E : Bool → CauchyLensEndpointAssemblyData)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    {C₁ b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ tip, C₁*(E tip).ρ ≤ S tip) :
    IsClosed (firstModeAugmentedExceptions E D C₁ b χ) := by
  have hc : IsCompact (curvedCut b χ) := by
    rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph hχ
  have ha := (d8InternalAirySectorInterfaces_isCompact (D false) (hCut false)).union
    (d8InternalAirySectorInterfaces_isCompact (D true) (hCut true))
  exact ((hc.union ha).union (d8ActualShortOriginalVerticals_isCompact E)).isClosed

set_option maxHeartbeats 1400000 in
theorem firstMode_augmented_carrier_subset_native_union_exceptions
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : D10NativeParentFamily) (R : D8StoppedArcRefinement N)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ} {C₁ b : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (χ : ℝ → ℝ) (Sasm : Set ℂ)
    (hCarrier : Sasm = ⋃ i, (d10StoppedSource E N R i).closedSource) :
    (⋃ t, d8AugmentedHeightParentCarrier E N R D C₁ b χ t) ⊆
      Sasm ∪ firstModeAugmentedExceptions E D C₁ b χ := by
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  have hSector (tip : Bool) (v : Option Bool)
      (h : z∈d8InternalAiryUnitAxis (D tip)
        (actualInternalAiryDirection (actualAuxAiryDirection v)) C₁ (E tip).ρ) :
      z∈d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ 

end
end Nuttall.DeficitII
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
end Nuttall.DeficitII
