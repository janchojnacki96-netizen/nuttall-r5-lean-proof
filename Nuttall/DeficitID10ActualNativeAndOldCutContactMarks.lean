import Nuttall.DeficitID10ActualNativeOldCutContactsOfSplice

namespace Nuttall.DeficitI

open Complex Set CurvedRoot LensCommonCollar
open RightStripBoundary RightStripGlobalGraph TruncatedDeformation

noncomputable section
set_option autoImplicit false

/-- A common finite height set for actual refined native intersections,
including same-parent subdivisions, and contacts with the original cut.
It does not mark contacts with any auxiliary sector or old vertical. -/
theorem exists_actual_native_and_old_cut_contact_marks
    (C E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ η > 0, ∀ {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
      {p : PhaseParameterVector} {circle : Bool → ℝ},
    p ∈ saddleParamDomain C E₀ → RightAnchor C E₀ X →
    ∀ (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle),
      ρ ∈ Ioc 0 Q.ρmax → ρ ≤ η →
      let E := J.contour.E
      let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R)
      let K := curvedCut (p 1) (LensEndpointActualLift.supportCut p X)
      ∃ N : Set ℂ, N.Finite ∧
        (∀ i j, i ≠ j → (A i).closedSource ∩ (A j).closedSource ⊆ N) ∧
        (∀ i, ((A i).closedSource ∩ K).Finite) ∧
        ∃ Y : Set ℝ, Y.Finite ∧
          (∀ i j, i ≠ j → im '' ((A i).closedSource ∩ (A j).closedSource) ⊆ Y) ∧
          (∀ i, im '' ((A i).closedSource ∩ K) ⊆ Y) := by
  obtain ⟨η,hη,hCut⟩ :=
    exists_actual_native_old_cut_contact_radius_of_splice_displacement C E₀ hE₀
  refine ⟨η,hη,?_⟩
  intro Q dlo dhi X ρ R₀ speed count p circle hp hX J hρ hCap E A K
  let RR := d8StoppedArcParents E J.N J.R
  obtain ⟨NP,hNP,hParent⟩ := J.parentContacts
  let N := CauchyPhysicalNativeCells.contactNodes RR NP
  have hN : N.Finite := CauchyPhysicalNativeCells.contactNodes_finite RR hNP
  have hNative (i j : D8StoppedArcIndex E J.N J.R) (hij : i ≠ j) :
      (A i).closedSource ∩ (A j).closedSource ⊆ N :=
    CauchyPhysicalNativeCells.physicalSources_inter_subset_nodes RR hParent hij
  have hK (i : D8StoppedArcIndex E J.N J.R) : ((A i).closedSource ∩ K).Finite :=
    hCut hp hX J hρ hCap i
  let NK : Set ℂ := ⋃ i, (A i).closedSource ∩ K
  have hNK : NK.Finite := Set.finite_iUnion hK
  refine ⟨N,hN,hNative,hK,im '' (N ∪ NK),(hN.union hNK).image im,?_,?_⟩
  · intro i j hij
    exact Set.image_mono (fun _ hz => Or.inl (hNative i j hij hz))
  · intro i
    exact Set.image_mono (fun _ hz => Or.inr (Set.mem_iUnion_of_mem i hz))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_native_and_old_cut_contact_marks
