import Nuttall.DeficitIIFirstModeIndexedSectorContacts
import Nuttall.DeficitIIFirstModeAugmentedCompactExceptions
import Nuttall.DeficitIIFirstModeAugmentedNormalProbes
import Nuttall.DeficitID10ActualStoppedExteriorTail
import Nuttall.DeficitID10ActualStoppedPointNonzero

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI CurvedRoot
open scoped Topology
noncomputable section

/-- All exceptional interfaces are treated on the actual native index.
Only the old cut contact is supplied separately; the sector and
vertical contacts are produced from the same frame and radius data. -/
theorem firstMode_actual_augmented_normal_probes_of_ae_cut_clearance
    (G : D10ActualStoppedContour)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    {b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hdhi : ∀ tip, 0 < dhi tip) (hC : ∀ tip, 2*dhi tip ≤ G.Q.C₁)
    (hCut : ∀ tip, G.Q.C₁*(G.E tip).ρ ≤ S tip)
    (hRadius : ∀ bank tip z, z∈d8StoppedNativeBankCarrier G.E G.N bank →
      (G.E tip).ρ≤‖z-(G.E tip).chart.tip‖)
    (hK : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource G.E G.N G.R i).support,
      (d10StoppedSource G.E G.N G.R i).point s ∉ curvedCut b χ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hMiss : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource G.E G.N G.R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ G.Sasm) :
    ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource G.E G.N G.R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉
          ⋃ t, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ t := by
  have hn : (⋃ i, (d10StoppedSource G.E G.N G.R i).closedSource) = G.Sasm := by
    change (⋃ i, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) i).closedSource) = G.Sasm
    rw [CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents G.E G.N G.R),
      d8StoppedContour_closedSources_eq G.E G.N G.Lip G.hLip, ← G.hSasm]
  have hSub := firstMode_augmented_carrier_subset_native_union_exceptions G.E G.N G.R (C₁:=G.Q.C₁) (b:=b) D χ G.Sasm hn.symm
  have hClosed := firstModeAugmentedExceptions_isClosed G.E D hχ hCut
  have hAway (i : D8StoppedArcIndex G.E G.N G.R) :
      ∀ᵐ s ∂volume.restrict (d10StoppedSource G.E G.N G.R i).support,
        (d10StoppedSource G.E G.N G.R i).point s ∉
          firstModeAugmentedExceptions G.E D G.Q.C₁ b χ := by
    let A := d10StoppedSource G.E G.N G.R i
    have hs := firstMode_stopped_indexed_sector_contacts_finite G.E G.N G.R D
      hFrames hdhi hC hCut hRadius i
    have hv := d8ActualShortOriginalVerticals_native_contacts_finite G.E G.N G.R hFrames hRadius i
    have hInj : InjOn A.point A.support := (d8StoppedArcParents G.E G.N G.R i.1).injective i.2
    have hS := A.ae_closedSource_diff_finite_nodes hs hInj
    have hV := A.ae_closedSource_diff_finite_nodes hv hInj
    filter_upwards [hK i,hS,hV] with s hOld hSeg hVert hz
    rcases hz with (hk | hsec) | hvert
    · exact hOld hk
    · exact hSeg.2 ⟨hSeg.1,hsec⟩
    · exact hVert.2 ⟨hVert.1,hvert⟩
  exact firstMode_normal_probes_miss_larger_carrier_of_ae_clearance circle kind hSub hClosed hAway hMiss


/-- The earlier finite-contact interface is retained as a corollary. -/
theorem firstMode_actual_augmented_normal_probes
    (G : D10ActualStoppedContour)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    {b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hdhi : ∀ tip, 0 < dhi tip) (hC : ∀ tip, 2*dhi tip ≤ G.Q.C₁)
    (hCut : ∀ tip, G.Q.C₁*(G.E tip).ρ ≤ S tip)
    (hRadius : ∀ bank tip z, z∈d8StoppedNativeBankCarrier G.E G.N bank →
      (G.E tip).ρ≤‖z-(G.E tip).chart.tip‖)
    (hK : ∀ i, ((d10StoppedSource G.E G.N G.R i).closedSource ∩ curvedCut b χ).Finite)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hMiss : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource G.E G.N G.R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ G.Sasm) :
    ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource G.E G.N G.R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉
          ⋃ t, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ t := by
  apply firstMode_actual_augmented_normal_probes_of_ae_cut_clearance G D hχ hFrames
    hdhi hC hCut hRadius ?_ circle kind hMiss
  intro i
  let A := d10StoppedSource G.E G.N G.R i
  have hInj : InjOn A.point A.support := (d8StoppedArcParents G.E G.N G.R i.1).injective i.2
  exact (A.ae_closedSource_diff_finite_nodes (hK i) hInj).mono (fun s hs h => hs.2 ⟨hs.1,h⟩)

end
end Nuttall.DeficitII
