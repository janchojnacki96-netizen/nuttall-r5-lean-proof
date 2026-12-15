import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitIIFirstModeAnalyticOffSameSignedCharts

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric CurvedRoot TruncatedDeformation
noncomputable section

set_option maxHeartbeats 3200000 in
/-- The excluded set in the signed analyticity theorem is exactly the
carrier of the physical square bands on the same refined contour. -/
theorem firstMode_refined_bad_eq_augmented_height_carrier
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (Lip : Bool → Set ℂ) {a b C₁ : ℝ} {χ : ℝ → ℝ}
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ) =
      ⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i := by
  intro A
  let N := ⋃ i, (A i).closedSource
  let V := ⋃ tip, actualOriginalVerticalDiskPiece E tip
  let Aux := ⋃ tip, actualInternalAiryOffCutInterfaces (D tip) C₁ (E tip).ρ
  have hFull : (⋃ tip, d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ) =
      d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ := by
    ext z
    constructor
    · intro hz
      obtain ⟨t,ht⟩ := mem_iUnion.mp hz
      cases t
      · exact Or.inl ht
      · exact Or.inr ht
    · rintro (hz|hz)
      · exact mem_iUnion_of_mem false hz
      · exact mem_iUnion_of_mem true hz
  have hNative : N = ⋃ i, (d8StoppedContourSource E M i).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M R)
  have heq : ((N ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)) =
      (((N ∪ curvedCut b χ) ∪ V) ∪ Aux) := by
    rw [← hFull,hNative]
    exact actual_stopped_bad_eq_augmented_physical_carrier E M Lip D hLip hTip hOut hEnds hAxis
  rw [show ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
       d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ) =
       (((N ∪ curvedCut b χ) ∪ V) ∪ Aux) from heq]
  ext z
  constructor
  · rintro (((hz | hz) | hz) | hz)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion_of_mem (Sum.inl i) hi
    · exact mem_iUnion_of_mem (Sum.inr none) hz
    · obtain ⟨tip,ht⟩ := mem_iUnion.mp hz
      exact mem_iUnion_of_mem (Sum.inr (some (Sum.inl tip))) ht
    · obtain ⟨tip,ht⟩ := mem_iUnion.mp hz
      rcases ht with hp | hl | hr
      · exact mem_iUnion_of_mem (Sum.inr (some (Sum.inr (tip,none)))) hp
      · rw [d8InternalAiryOblique_eq_unitAxis] at hl
        exact mem_iUnion_of_mem (Sum.inr (some (Sum.inr (tip,some false)))) hl
      · rw [d8InternalAiryOblique_eq_unitAxis] at hr
        exact mem_iUnion_of_mem (Sum.inr (some (Sum.inr (tip,some true)))) hr
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases i with i | (_ | t)
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion_of_mem i hi)))
    · exact Or.inl (Or.inl (Or.inr hi))
    · rcases t with tip | ⟨tip,k⟩
      · exact Or.inl (Or.inr (mem_iUnion_of_mem tip hi))
      · apply Or.inr
        apply mem_iUnion_of_mem tip
        cases k with
        | none => exact Or.inl hi
        | some k =>
          have hh : z∈d8InternalAiryOblique (D tip) k C₁ (E tip).ρ := by
            rw [d8InternalAiryOblique_eq_unitAxis]
            exact hi
          cases k
          · exact Or.inr (Or.inl hh)
          · exact Or.inr (Or.inr hh)

end
end Nuttall.DeficitII
