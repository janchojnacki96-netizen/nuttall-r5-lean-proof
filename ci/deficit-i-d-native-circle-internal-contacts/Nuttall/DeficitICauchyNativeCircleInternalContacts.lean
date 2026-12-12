import Nuttall.DeficitIActualOriginalSourceCircleAngles
import Nuttall.DeficitICauchyLensEndpointOffContour
import Nuttall.DeficitILensEndpointActualExit
import Nuttall.DeficitINativeCirclePhysicalNormal

/-! Finite contacts on the literal native Fin24 circle cells: the original
physical Mellin source and the two in-disk oblique Airy chart rays. The latter
are not the clipped opened lip, which starts at the first exit. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds CurvedRoot
open LensEndpointAngles LensEndpointActualExit

noncomputable section
set_option autoImplicit false

theorem CauchyLensEndpointAssemblyData.nativeCircle_closedSource_subset_sphere
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) :
    (E.analyticSource (.inl i)).closedSource ⊆ {z : ℂ | ‖z-E.chart.tip‖=E.ρ} := by
  have himage :
      (E.analyticSource (.inl i)).closedSource = E.cellPoint i '' Icc 0 (E.cellLen i) := by
    rw [E.analyticSource_closedSource]
    exact (isCompact_Icc.image_of_continuousOn (E.cellFinite i).continuousOn).isClosed.closure_eq
  rw [himage]
  rintro _ ⟨s,_,rfl⟩
  change ‖E.point (.inl i) s-E.chart.tip‖=E.ρ
  simpa only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero,
    abs_of_pos E.ρ_pos] using E.cell_normal_norm_sub_center i s 0 1 1

/-- This is a point-set result, on the actual parametrized source, not
merely a statement about angles on an open circle. -/
theorem exists_nativeCircle_originalSource_finite_contacts (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ (P : PhaseParameterVector) (X : ℝ), P∈saddleParamDomain C E →
      RightAnchor C E X →
      ∀ (tip : Bool) (F : CauchyLensEndpointAssemblyData),
        F.chart.tip=d8CircleCenter (P 0) (P 1) tip → F.ρ≤η → ∀ i : Fin 24,
        let χ := closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X
        ((F.analyticSource (.inl i)).closedSource ∩
          range (physicalMomentPoint (P 0) (P 1) χ)).Finite := by
  obtain ⟨η,hη,hK⟩ := exists_actual_cut_circle_singleton C E hE
  refine ⟨min η (endpointBMin C E),lt_min hη (endpointBMin_pos hE),?_⟩
  intro P X hP hX tip F hTip hF i χ
  have hBlo : endpointBMin C E≤P 1 := by simpa [parameterLower] using hP.1.1 1
  have hρη : F.ρ≤η := hF.trans (min_le_left _ _)
  have hρb : F.ρ≤P 1 := hF.trans ((min_le_right _ _).trans hBlo)
  have hL : χ (-P 1)=P 0 := by
    simpa only [neg_one_mul] using
      closedZeroCoordinate_tip (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X (-1) (Or.inr rfl)
  have hR : χ (P 1)=P 0 := by
    simpa only [one_mul] using
      closedZeroCoordinate_tip (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X 1 (Or.inl rfl)
  obtain ⟨w,hw⟩ := hK P X hP hX tip F.ρ F.ρ_pos hρη
  let A := d8CircleCenter (P 0) (P 1) tip
  let Sph : Set ℂ := {v : ℂ | ‖v-A‖=F.ρ}
  have hw' : curvedCut (P 1) χ ∩ Sph = {w} := hw
  have hv : physicalUpwardRayCarrier (P 0) (P 1) ∩ Sph =
      {d8CircleRay (P 0) (P 1) F.ρ tip 0} :=
    actual_upward_rays_circle_singleton _ tip F.ρ_pos hρb
  have hFin : (range (physicalMomentPoint (P 0) (P 1) χ) ∩ Sph).Finite := by
    rw [physicalMomentPoint_range_eq ⟨hL,hR⟩,union_inter_distrib_right,hw',hv]
    exact (finite_singleton _).union (finite_singleton _)
  apply hFin.subset
  intro z hz
  have h := F.nativeCircle_closedSource_subset_sphere i hz.1
  change ‖z-F.chart.tip‖=F.ρ at h
  rw [hTip] at h
  exact ⟨hz.2,h⟩

/-- The exact oblique ray image restricted to the inside of its own physical
disk. Keeping the physical disk in the definition keeps this set independent
of a later choice of the first exit witness. -/
def d8InternalAiryOblique {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (bank : Bool) (C₁ ρ : ℝ) : Set ℂ :=
  ((D.Z ∘ lensRay bank) '' Icc 0 (C₁*ρ)) ∩ closedBall A ρ

theorem d8InternalAiryOblique_isCompact {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (bank : Bool) (hCut : C₁*ρ≤S) :
    IsCompact (d8InternalAiryOblique D bank C₁ ρ) := by
  have hc : ContinuousOn (D.Z ∘ lensRay bank) (Icc 0 (C₁*ρ)) := by
    intro t ht
    have hm : lensRay bank t∈closedBall (0:ℂ) S := by
      rw [←airyDirection_mul_eq_lensRay,mem_closedBall,dist_zero_right,norm_mul,
        cauchyAiryLensDirection_unit,one_mul,Complex.norm_of_nonneg ht.1]
      exact ht.2.trans hCut
    exact ((D.analytic _ hm).continuousAt.comp (lensRay_jet bank t).1.continuousAt).continuousWithinAt
  exact (isCompact_Icc.image_of_continuousOn hc).inter_right isClosed_closedBall

theorem d8InternalAiryOblique_ownCircle_singleton
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (bank : Bool) (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hρ : 0<ρ) (hCut : C₁*ρ≤S) :
    ∃ t : ℝ, t∈Ioo 0 (C₁*ρ) ∧
      d8InternalAiryOblique D bank C₁ ρ ∩ {z : ℂ | ‖z-A‖=ρ}
        = {D.Z (lensRay bank t)} := by
  obtain ⟨t,ht₀,ht₁,_,_,hRadius,_,_,hUnique⟩ :=
    physical_lens_ray_first_exit D bank hdhi hC hρ hCut
  refine ⟨t,⟨ht₀,ht₁⟩,Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨⟨⟨u,hu,rfl⟩,_⟩,hZ⟩
    have he : u=t := hUnique u ⟨hu.1,hu.2.trans hCut⟩ hZ
    exact mem_singleton_iff.mpr (congrArg (D.Z ∘ lensRay bank) he)
  · intro z hz
    rw [mem_singleton_iff.mp hz]
    refine ⟨⟨⟨t,⟨ht₀.le,ht₁.le⟩,rfl⟩,?_⟩,hRadius⟩
    exact mem_closedBall.mpr (by rw [dist_eq_norm,hRadius])

/-- The true angular chart rays meet any native cell in at most the two
physically attained first exit points. Neither carrier is a fake chord or a
part of the exterior continuation. -/
theorem CauchyLensEndpointAssemblyData.nativeCircle_ownObliques_finite_contacts
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    {L : ℂ→ℂ} {r S dlo dhi K C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L r S dlo dhi K)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : C₁*E.ρ≤S) :
    ((E.analyticSource (.inl i)).closedSource ∩
      (d8InternalAiryOblique D false C₁ E.ρ ∪ d8InternalAiryOblique D true C₁ E.ρ)).Finite := by
  obtain ⟨t,_,ht⟩ := d8InternalAiryOblique_ownCircle_singleton D false hdhi hC E.ρ_pos hCut
  obtain ⟨u,_,hu⟩ := d8InternalAiryOblique_ownCircle_singleton D true hdhi hC E.ρ_pos hCut
  have hFin : ((d8InternalAiryOblique D false C₁ E.ρ ∪ d8InternalAiryOblique D true C₁ E.ρ) ∩
      {z : ℂ | ‖z-E.chart.tip‖=E.ρ}).Finite := by
    rw [union_inter_distrib_right,ht,hu]
    exact (finite_singleton _).union (finite_singleton _)
  exact hFin.subset (fun _ hz => ⟨hz.2,E.nativeCircle_closedSource_subset_sphere i hz.1⟩)

/-- Distinct endpoint disks are really separated. No chart extension to the
opposite endpoint and no assertion about the cut away from these disks. -/
theorem d8InternalAiryOblique_oppositeSphere_disjoint
    {A B : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ σ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (bank : Bool) (hsep : ρ+σ<‖A-B‖) :
    Disjoint (d8InternalAiryOblique D bank C₁ ρ) {z : ℂ | ‖z-B‖=σ} := by
  apply Set.disjoint_left.mpr
  intro z hz hs
  change ‖z-B‖=σ at hs
  have hA : ‖z-A‖≤ρ := by simpa only [dist_eq_norm] using mem_closedBall.mp hz.2
  have h := norm_sub_le A z B
  rw [norm_sub_rev A z,hs] at h
  have hB : ‖A-B‖≤ρ+σ := by linarith only [h,hA]
  exact (not_lt_of_ge hB) hsep

end
end Nuttall.DeficitI
