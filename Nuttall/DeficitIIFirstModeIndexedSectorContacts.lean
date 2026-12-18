import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI
noncomputable section

/-- Both tips' actual compact interfaces keep finite contacts with every
native endpoint source, using the exact same E and physical charts. -/
theorem firstMode_frames_indexed_sector_contacts_finite
    (E : Bool → CauchyLensEndpointAssemblyData) {L : Bool→ℂ→ℂ}
    {r S dlo dhi K : Bool → ℝ} {C₁ : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hdhi : ∀ tip, 0<dhi tip) (hC : ∀ tip, 2*dhi tip≤C₁) (hCut : ∀ tip, C₁*(E tip).ρ≤S tip)
    (tip : Bool) (p : CauchyLensEndpointPiece) :
    (((E tip).analyticSource p).closedSource ∩
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
       d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)).Finite := by
  have hOwn := (E tip).nativeFrame_internalSectorInterfaces_finite_contacts p (D tip)
    (hdhi tip) (hC tip) (hCut tip)
  have hOpp : (((E tip).analyticSource p).closedSource ∩
      d8InternalAirySectorInterfaces (D (!tip)) C₁ (E (!tip)).ρ).Finite := by
    have hD := d8NativeFrame_oppositeClosedDisk_disjoint E hFrames tip p
    apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
    intro z hz
    exact (Set.disjoint_left.mp hD hz.1
      (d8InternalAirySectorInterfaces_subset_closedBall (D (!tip)) hz.2)).elim
  rw [inter_union_distrib_left]
  cases tip
  · exact hOwn.union hOpp
  · exact hOpp.union hOwn

/-- Exact contact transfer for the true stopped lip or any of its literal
subcells. The input is only the certified geometric radius inequality on
that same support, not an assumed bound on the number of contacts. -/
theorem firstMode_exterior_indexed_sector_contacts_finite
    (E : Bool → CauchyLensEndpointAssemblyData) {L : Bool→ℂ→ℂ}
    {r S dlo dhi K : Bool → ℝ} {C₁ : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hdhi : ∀ tip, 0<dhi tip) (hC : ∀ tip, 2*dhi tip≤C₁) (hCut : ∀ tip, C₁*(E tip).ρ≤S tip)
    {W : Set ℂ} (hRadius : ∀ tip z, z∈W → (E tip).ρ≤‖z-(E tip).chart.tip‖) :
    (W ∩ (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
           d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)).Finite := by
  have hOne (tip : Bool) :
      (W ∩ d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ).Finite := by
    let J := d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ
    have hCells : (⋃ i : Fin 24, ((E tip).analyticSource (.inl i)).closedSource ∩ J).Finite :=
      Set.finite_iUnion (fun i => (E tip).nativeFrame_internalSectorInterfaces_finite_contacts
        (.inl i) (D tip) (hdhi tip) (hC tip) (hCut tip))
    apply hCells.subset
    intro z hz
    have hb := d8InternalAirySectorInterfaces_subset_closedBall (D tip) hz.2
    have hl : ‖z-(E tip).chart.tip‖≤(E tip).ρ := by
      simpa only [dist_eq_norm] using mem_closedBall.mp hb
    have hSphere : z∈{v : ℂ | ‖v-(E tip).chart.tip‖=(E tip).ρ} :=
      le_antisymm hl (hRadius tip z hz.1)
    rw [← (E tip).circle_closedSources] at hSphere
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hSphere
    exact Set.mem_iUnion.mpr ⟨i,hi,hz.2⟩
  rw [inter_union_distrib_left]
  exact (hOne false).union (hOne true)

theorem firstMode_stopped_indexed_sector_contacts_finite
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool → ℝ} {C₁ : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hdhi : ∀ tip, 0<dhi tip) (hC : ∀ tip, 2*dhi tip≤C₁) (hCut : ∀ tip, C₁*(E tip).ρ≤S tip)
    (hRadius : ∀ bank tip z, z∈d8StoppedNativeBankCarrier E M bank →
      (E tip).ρ≤‖z-(E tip).chart.tip‖)
    (i : D8StoppedArcIndex E M R) :
    let J := d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
      d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ
    ((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i).closedSource ∩ J).Finite := by
  intro J
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨bank,j⟩
  · change (((E tip).analyticSource p).closedSource ∩ J).Finite
    exact firstMode_frames_indexed_sector_contacts_finite E D hFrames hdhi hC hCut tip p
  · change (((R bank j).cells.source k).closedSource ∩ J).Finite
    have hF := firstMode_exterior_indexed_sector_contacts_finite E D hdhi hC hCut (hRadius bank)
    apply hF.subset
    intro z hz
    have hp := (R bank j).cells.source_subset_parent k hz.1
    exact ⟨Or.inr (mem_iUnion_of_mem j hp),hz.2⟩


end
end Nuttall.DeficitII
