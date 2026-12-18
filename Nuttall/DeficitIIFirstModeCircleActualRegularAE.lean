import Nuttall.DeficitIIFirstModeNativeCircleTransverseAE
import Nuttall.DeficitIIFirstModeIndexedSectorContacts
import Nuttall.DeficitICauchyNativeCircleInternalContacts

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open TruncatedDeformation CurvedRoot RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open LensEndpointAngles LensEndpointActualExit
noncomputable section

/-- Exclude the *actual* original source and internal sector interfaces
on a native circle cell. Finiteness of the original source contacts
is a consequence of the cut singleton and the two physical rays;
no general finite-contact assumption is added for that source. -/
theorem firstMode_native_circle_ae_off_source_and_internal
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {a b C₁ : ℝ} {χ : ℝ → ℝ}
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip
      (L tip) (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hdhi : ∀ tip, 0<dhi tip) (hC : ∀ tip, 2*dhi tip≤C₁)
    (hClip : ∀ tip, C₁*(E tip).ρ≤S tip)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (tip : Bool) (cell : Fin 24)
    (k : Fin (d8StoppedArcParents E N R (Sum.inl (tip,.inl cell))).count)
    (hTip : (E tip).chart.tip=d8CircleCenter a b tip)
    (hρb : (E tip).ρ≤b)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(E tip).chart.tip‖=(E tip).ρ}={z})
    {levels : Set ℝ} (hLevels : levels.Finite) :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,.inl cell),k⟩
    let A := d10StoppedSource E N R i
    ∀ᵐ s ∂volume.restrict A.support,
      s∈(E tip).interior (.inl cell) ∧ A.point s∈A.closedSource ∧
      A.point s∉range (physicalMomentPoint a b χ) ∧
      A.point s∉d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∧
      A.point s∉d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ ∧
      (A.point s).im ∉ levels ∧ (A.point s).im ≠ 0 ∧
      (A.point s).im ≠ (E tip).chart.tip.im-(E tip).ρ ∧
      (A.point s).im ≠ (E tip).chart.tip.im+(E tip).ρ ∧
      (A.tangent s).im ≠ 0 ∧ (A.point s).re ≠ (E tip).chart.tip.re := by
  intro i A
  let Src := range (physicalMomentPoint a b χ)
  let Bad := d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
    d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ
  let Sph := {w : ℂ | ‖w-(E tip).chart.tip‖=(E tip).ρ}
  obtain ⟨z,hz⟩ := hCut
  have hray : physicalUpwardRayCarrier a b ∩ Sph =
      {d8CircleRay a b (E tip).ρ tip 0} := by
    simpa only [Sph,hTip] using actual_upward_rays_circle_singleton a tip (E tip).ρ_pos hρb
  have hSrc : (Src ∩ Sph).Finite := by
    change (range (physicalMomentPoint a b χ) ∩ Sph).Finite
    rw [physicalMomentPoint_range_eq hEnds,union_inter_distrib_right,hz,hray]
    exact (finite_singleton _).union (finite_singleton _)
  have hCell : A.closedSource⊆Sph :=
    (E tip).nativeCircle_closedSource_subset_sphere cell
  have hCellSrc : (A.closedSource∩Src).Finite :=
    hSrc.subset (fun _ hw => ⟨hw.2,hCell hw.1⟩)
  have hCellBad : (A.closedSource∩Bad).Finite :=
    firstMode_frames_indexed_sector_contacts_finite E D hFrames hdhi hC hClip tip (.inl cell)
  have hJ : (A.closedSource∩(Src∪Bad)).Finite := by
    rw [inter_union_distrib_left]
    exact hCellSrc.union hCellBad
  have hFull := firstMode_native_circle_ae_transverse_of_finite_marks
    (E:=E) (N:=N) (R:=R) tip cell k (Src∪Bad) (hLevels.insert (0:ℝ)) hJ
  filter_upwards [hFull] with s h
  rcases h with ⟨hi,hOn,hMiss,hMarks,hLo,hHi,hT,hRe⟩
  exact ⟨hi,hOn,fun h => hMiss (Or.inl h),
    fun h => hMiss (Or.inr (Or.inl h)),fun h => hMiss (Or.inr (Or.inr h)),
    fun h => hMarks (Or.inr h),fun h => hMarks (Or.inl h),hLo,hHi,hT,hRe⟩

end
end Nuttall.DeficitII
