import Nuttall.DeficitIActualAugmentedOrderedHeightBand

/-! For the literal local-analyticity predicate, the old source
and all four Airy axes are covered by the finite augmented atlas.
The negative model axis is already part of K, not a duplicate edge. -/
namespace Nuttall.DeficitI

open Complex Set TruncatedDeformation CurvedRoot
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 2200000 in
theorem d8ActualStoppedH_analyticBad_subset_augmentedHeightCarrier
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (Lip : Bool → Set ℂ) {a b C₁ : ℝ} {χ : ℝ → ℝ}
    {Lchart : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip
      (Lchart tip) (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip = cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o = if t then I else -I)
    (hEnds : χ (-b) = a ∧ χ b = a)
    (hZ : ∀ tip : Bool, (E tip).chart.Z = (D tip).Z)
    (hCut : ∀ tip : Bool, C₁ * (E tip).ρ ≤ S tip)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 (S tip) →
      (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i
    Bad ⊆ carrier := by
  intro A Bad carrier
  have hMember (i : D8AugmentedHeightParent E M R) :
      d8AugmentedHeightParentCarrier E M R D C₁ b χ i ⊆ carrier := by
    intro z hz
    exact mem_iUnion_of_mem i hz
  have hNative : (⋃ k, (A k).closedSource) ⊆ carrier := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    exact hMember (.inl k) hk
  have hK : curvedCut b χ ⊆ carrier := hMember (.inr none)
  have hV (tip : Bool) : actualOriginalVerticalDiskPiece E tip ⊆ carrier :=
    hMember (.inr (some (.inl tip)))
  have hSplit : ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) =
      ((⋃ k, (A k).closedSource) ∪ curvedCut b χ) ∪ ⋃ tip, actualOriginalVerticalDiskPiece E tip := by
    have hPar : (⋃ k, (A k).closedSource) = ⋃ k, (d8StoppedContourSource E M k).closedSource :=
      CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M R)
    rw [hPar]
    exact actual_native_union_original_source_eq_cut_and_inside_vertical E M Lip hLip hTip hOut hEnds
  have hSector (tip : Bool) : d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ ⊆ carrier := by
    intro z hz
    rcases hz with (hp|hn)|(hl|hr)
    · exact hMember (.inr (some (.inr (tip,none)))) hp
    · obtain ⟨⟨t,ht,he⟩,_⟩ := hn
      change (D tip).Z ((-1:ℂ)*(t:ℂ))=z at he
      rw [neg_one_mul] at he
      apply hK
      rw [←he,←hZ tip]
      exact hAxis tip t ⟨ht.1,ht.2.trans (hCut tip)⟩
    · rw [d8InternalAiryOblique_eq_unitAxis] at hl
      exact hMember (.inr (some (.inr (tip,some false)))) hl
    · rw [d8InternalAiryOblique_eq_unitAxis] at hr
      exact hMember (.inr (some (.inr (tip,some true)))) hr
  intro z hz
  change z∈((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
    (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
      d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ) at hz
  rw [hSplit] at hz
  rcases hz with ((hn|hk)|hv)|(hl|hr)
  · exact hNative hn
  · exact hK hk
  · obtain ⟨tip,ht⟩ := mem_iUnion.mp hv
    exact hV tip ht
  · exact hSector false hl
  · exact hSector true hr

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_analyticBad_subset_augmentedHeightCarrier
