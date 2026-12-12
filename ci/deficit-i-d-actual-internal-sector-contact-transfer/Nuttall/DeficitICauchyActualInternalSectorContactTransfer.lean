import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces
import Nuttall.DeficitICauchyEndpointFramePair

/-! Both complete actual endpoint frames versus both compact internal
Airy sector sets. For opposite tips the actual already-verified closed
envelopes exclude the other physical disk, including its own boundary. -/
namespace Nuttall.DeficitI

open Complex Set Metric

noncomputable section
set_option autoImplicit false

theorem d8NativeFrame_oppositeClosedDisk_disjoint
    (E : Bool → CauchyLensEndpointAssemblyData)
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (tip : Bool) (p : CauchyLensEndpointPiece) :
    Disjoint ((E tip).analyticSource p).closedSource
      (closedBall (E (!tip)).chart.tip (E (!tip)).ρ) := by
  apply Set.disjoint_left.mpr
  intro z hz hb
  have hf : z∈(E tip).closedEnvelope := Or.inr (Set.mem_iUnion.mpr ⟨p,hz⟩)
  have ho : z∈(E (!tip)).closedEnvelope := Or.inl hb
  cases tip
  · exact Set.disjoint_left.mp hFrames ho hf
  · exact Set.disjoint_left.mp hFrames hf ho

/-- Both tips' actual compact interfaces keep finite contacts with every
native endpoint source, using the exact same E and physical charts. -/
theorem d8ActualFrames_internalSectorUnion_finite_contacts
    (E : Bool → CauchyLensEndpointAssemblyData) {L : Bool→ℂ→ℂ}
    {r S dlo dhi K C₁ : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) r S dlo dhi K)
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : ∀ tip, C₁*(E tip).ρ≤S)
    (tip : Bool) (p : CauchyLensEndpointPiece) :
    (((E tip).analyticSource p).closedSource ∩
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
       d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)).Finite := by
  have hOwn := (E tip).nativeFrame_internalSectorInterfaces_finite_contacts p (D tip)
    hdhi hC (hCut tip)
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
theorem d8ActualExteriorCarrier_internalSectorUnion_finite_contacts
    (E : Bool → CauchyLensEndpointAssemblyData) {L : Bool→ℂ→ℂ}
    {r S dlo dhi K C₁ : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) r S dlo dhi K)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : ∀ tip, C₁*(E tip).ρ≤S)
    {W : Set ℂ} (hRadius : ∀ tip z, z∈W → (E tip).ρ≤‖z-(E tip).chart.tip‖) :
    (W ∩ (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
           d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)).Finite := by
  have hOne (tip : Bool) :
      (W ∩ d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ).Finite := by
    let J := d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ
    have hCells : (⋃ i : Fin 24, ((E tip).analyticSource (.inl i)).closedSource ∩ J).Finite :=
      Set.finite_iUnion (fun i => (E tip).nativeFrame_internalSectorInterfaces_finite_contacts
        (.inl i) (D tip) hdhi hC (hCut tip))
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

end
end Nuttall.DeficitI
