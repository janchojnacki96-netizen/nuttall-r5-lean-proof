import Nuttall.DeficitIIFirstModeAugmentedPhysicalProbes
import Nuttall.DeficitIIFirstModeD9NativeProbeFarBound
import Nuttall.DeficitIIFirstModeD9CircleProbeNonreal

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI CurvedRoot
open scoped Topology
noncomputable section

/-- A native circle cell with a single old-cut intersection needs
no global old-cut contact hypothesis: its own native probe clearance
suffices to avoid the augmented carrier on both signed sides. -/
theorem firstMode_circle_augmented_normal_probes_of_single_cut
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
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (hOne : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E tip).chart.tip‖=(G.E tip).ρ}={z})
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    (∀ᵐ s ∂volume.restrict A.support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ G.Sasm) →
    ∀ᵐ s ∂volume.restrict A.support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉
          ⋃ t, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ t := by
  intro i A hMiss
  have hn : (⋃ i, (d10StoppedSource G.E G.N G.R i).closedSource) = G.Sasm := by
    change (⋃ i, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) i).closedSource) = G.Sasm
    rw [CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents G.E G.N G.R),
      d8StoppedContour_closedSources_eq G.E G.N G.Lip G.hLip, ← G.hSasm]
  have hSub := firstMode_augmented_carrier_subset_native_union_exceptions G.E G.N G.R (C₁:=G.Q.C₁) (b:=b) D χ G.Sasm hn.symm
  have hClosed := firstModeAugmentedExceptions_isClosed G.E D hχ hCut
  have hK : (A.closedSource ∩ curvedCut b χ).Finite := by
    obtain ⟨z,hz⟩ := hOne
    apply (Set.finite_singleton z).subset
    intro w hw
    rw [← hz]
    exact ⟨hw.2,(G.E tip).nativeCircle_closedSource_subset_sphere cell
      ((d8StoppedArcParents G.E G.N G.R i.1).source_subset_parent i.2 hw.1)⟩
  have hs := firstMode_stopped_indexed_sector_contacts_finite G.E G.N G.R D
    hFrames hdhi hC hCut hRadius i
  have hv := d8ActualShortOriginalVerticals_native_contacts_finite G.E G.N G.R hFrames hRadius i
  let J := firstModeAugmentedExceptions G.E D G.Q.C₁ b χ
  have hFin : (A.closedSource ∩ J).Finite := by
    apply ((hK.union hs).union hv).subset
    intro z hz
    rcases hz.2 with (hk | hsec) | hvert
    · exact Or.inl (Or.inl ⟨hz.1,hk⟩)
    · exact Or.inl (Or.inr ⟨hz.1,hsec⟩)
    · exact Or.inr ⟨hz.1,hvert⟩
  have hInj : InjOn A.point A.support :=
    (d8StoppedArcParents G.E G.N G.R i.1).injective i.2
  have hA := A.ae_closedSource_diff_finite_nodes hFin hInj
  filter_upwards [hA,hMiss] with s hs hN
  intro τ hτ
  have hz : A.point s ∉ J := fun h => hs.2 ⟨hs.1,h⟩
  have hT := firstMode_stopped_probe_tendsto G circle kind i τ s
  filter_upwards [hN τ hτ,hT.eventually (hClosed.isOpen_compl.mem_nhds hz)] with h hn hj
  intro ht
  exact (hSub ht).elim hn hj

end
end Nuttall.DeficitII
