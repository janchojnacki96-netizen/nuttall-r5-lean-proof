import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitIActualEndpointProfileMarksAndNativeImage
import Nuttall.DeficitICauchyActualStoppedH

/-! Enlarge one already fixed physical event set by the literal
endpoint-profile and seam heights, before any growing square. The
three native/old/internal contact clauses are exact projections
of the same augmented-parent incidence. -/

namespace Nuttall.DeficitI

open Complex Set CurvedRoot TruncatedDeformation LensCommonCollar

noncomputable section
set_option autoImplicit false

theorem exists_actual_endpoint_enlarged_fixed_event_marks
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (b ρ : ℝ) (χ : ℝ → ℝ) (stop : Bool → Bool → ℝ) (old : Finset ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let C := d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ
    let aux := fun j : Bool×Option Bool => d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) Q.C₁ (E j.1).ρ
    (∀ i j, i ≠ j → ∀ z ∈ C i ∩ C j, z.im ∈ (old : Set ℝ)) →
    ∃ marks : Finset ℝ,
      (old : Set ℝ) ⊆ (marks : Set ℝ) ∧
      actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ⊆ (marks : Set ℝ) ∧
      (∀ tip, d8ActualStoppedLensSeam E Q tip ∈ (marks : Set ℝ)) ∧
      (∀ i j z, z ∈ (A i).closedSource → (z ∈ curvedCut b χ ∨ z ∈ aux j) →
        z.im ∈ (marks : Set ℝ)) ∧
      (∀ j z, z ∈ curvedCut b χ → z ∈ aux j → z.im ∈ (marks : Set ℝ)) ∧
      (∀ j tip z, z ∈ aux j → z ∈ actualOriginalVerticalDiskPiece E tip →
        z.im ∈ (marks : Set ℝ)) := by
  intro A C aux hContact
  classical
  let extra := actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ∪
    range (d8ActualStoppedLensSeam E Q)
  have hFin : extra.Finite :=
    (actualEndpointProfileEndpointHeights_finite E Q.C₁ ρ Q.c₁ stop).union (finite_range _)
  let marks := old ∪ hFin.toFinset
  have hOld : (old : Set ℝ) ⊆ (marks : Set ℝ) := by
    intro y hy
    exact Finset.mem_union.mpr (Or.inl hy)
  have hExtra : extra ⊆ (marks : Set ℝ) := by
    intro y hy
    exact Finset.mem_union.mpr (Or.inr (hFin.mem_toFinset.mpr hy))
  let K : D8AugmentedHeightParent E M R := Sum.inr none
  let Air : Bool×Option Bool → D8AugmentedHeightParent E M R :=
    fun j => Sum.inr (some (Sum.inr j))
  let V : Bool → D8AugmentedHeightParent E M R :=
    fun tip => Sum.inr (some (Sum.inl tip))
  have hKA (j : Bool×Option Bool) : K ≠ Air j := by simp [K,Air]
  have hAV (j : Bool×Option Bool) (tip : Bool) : Air j ≠ V tip := by simp [Air,V]
  refine ⟨marks,hOld,(fun _ h => hExtra (Or.inl h)),(fun tip => hExtra (Or.inr ⟨tip,rfl⟩)),?_,?_,?_⟩
  · intro i j z hz hs
    apply hOld
    rcases hs with hK|hA
    · exact hContact (Sum.inl i) K (by simp [K]) z ⟨hz,hK⟩
    · exact hContact (Sum.inl i) (Air j) (by simp [Air]) z ⟨hz,hA⟩
  · intro j z hz ha
    exact hOld (hContact K (Air j) (hKA j) z ⟨hz,ha⟩)
  · intro j tip z ha hv
    exact hOld (hContact (Air j) (V tip) (hAV j tip) z ⟨ha,hv⟩)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_endpoint_enlarged_fixed_event_marks
