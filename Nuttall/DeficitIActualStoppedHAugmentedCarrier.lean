import Nuttall.DeficitIActualInsideCutExactNegativeAxis
import Nuttall.DeficitICauchyDirectedStoppedContour
import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot LensCommonCollar
noncomputable section

/-- Original source piece not already supplied by the stopped native
ray. It has exactly the old vertical travel from the tip to its own
circle, retaining the common circle endpoint. -/
def actualOriginalVerticalDiskPiece (E : Bool→CauchyLensEndpointAssemblyData)
    (tip : Bool) : Set ℂ :=
  (fun t : ℝ => (E tip).chart.tip+(E tip).o*(t:ℂ)) '' Icc 0 (E tip).ρ

set_option maxHeartbeats 2500000 in
/-- Exact old-source split on the same physical native contour. Its
unbounded original vertical pieces are not inserted a second time
into the face atlas. -/
theorem actual_native_union_original_source_eq_cut_and_inside_vertical
    (E : Bool→CauchyLensEndpointAssemblyData) (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (Lip : Bool→Set ℂ) {a b : ℝ} {χ : ℝ→ℝ}
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a) :
    let nativeCarrier := ⋃ k, (d8StoppedContourSource E M k).closedSource
    nativeCarrier ∪ range (physicalMomentPoint a b χ) =
      (nativeCarrier ∪ curvedCut b χ) ∪ ⋃ tip, actualOriginalVerticalDiskPiece E tip := by
  intro nativeCarrier
  have hNative : nativeCarrier=(⋃ tip, d8StoppedCircleRayCarrier E tip)∪(⋃ bank,Lip bank) :=
    d8StoppedContour_closedSources_eq E M Lip hLip
  rw [physicalMomentPoint_range_eq hEnds]
  have hRayForm {z : ℂ} (hz : z∈physicalUpwardRayCarrier a b) :
      ∃ tip : Bool, ∃ t : ℝ, 0≤t ∧ z=(E tip).chart.tip+(E tip).o*(t:ℂ) := by
    rcases hz.2 with hL|hU
    · refine ⟨false,-b-z.im,sub_nonneg.mpr hL,?_⟩
      rw [hTip false,hOut false]
      apply Complex.ext
      · simpa [Complex.add_re,Complex.mul_re,cartPoint_re] using hz.1
      · simp [Complex.add_im,Complex.mul_im,cartPoint_im] <;> ring
    · refine ⟨true,z.im-b,sub_nonneg.mpr hU,?_⟩
      rw [hTip true,hOut true]
      apply Complex.ext
      · simpa [Complex.add_re,Complex.mul_re,cartPoint_re] using hz.1
      · simp [Complex.add_im,Complex.mul_im,cartPoint_im] <;> ring
  have hRayMem (tip : Bool) (t : ℝ) (ht : 0≤t) :
      (E tip).chart.tip+(E tip).o*(t:ℂ)∈physicalUpwardRayCarrier a b := by
    rw [hTip tip,hOut tip]
    cases tip
    · refine ⟨?_,Or.inl ?_⟩
      · simp [Complex.add_re,Complex.mul_re,cartPoint_re]
      · simp only [Bool.false_eq_true,ite_false,Complex.add_im,Complex.mul_im,Complex.neg_re,
          Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,cartPoint_im]
        linarith only [ht]
    · refine ⟨?_,Or.inr ?_⟩
      · simp [Complex.add_re,Complex.mul_re,cartPoint_re]
      · simp only [ite_true,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
          Complex.ofReal_im,Complex.ofReal_re,cartPoint_im]
        linarith only [ht]
  ext z
  constructor
  · rintro (hz|(hk|hr))
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hk)
    · obtain ⟨tip,t,ht,he⟩ := hRayForm hr
      by_cases htR : t ≤ (E tip).ρ
      · exact Or.inr (mem_iUnion_of_mem tip ⟨t,⟨ht,htR⟩,he.symm⟩)
      · apply Or.inl
        apply Or.inl
        rw [hNative]
        refine Or.inl (mem_iUnion_of_mem tip (Or.inr ⟨t-(E tip).ρ,sub_nonneg.mpr (le_of_lt (lt_of_not_ge htR)),?_⟩))
        unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
        rw [show (E tip).ρ+(t-(E tip).ρ)=t by ring]
        exact he.symm
  · rintro ((h|h)|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨tip,⟨t,ht,rfl⟩⟩ := mem_iUnion.mp h
      exact Or.inr (Or.inr (hRayMem tip t ht.1))

set_option maxHeartbeats 2900000 in
/-- The distinct actual physical curves for the augmented face atlas:
native contours, old K, two short original verticals, and only three
internal Airy axes per endpoint. This is exactly the set excluded by
literal H analyticity, including circle contacts, without ever
counting the old negative axis or unbounded ray twice. -/
theorem actual_stopped_bad_eq_augmented_physical_carrier
    (E : Bool→CauchyLensEndpointAssemblyData) (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (Lip : Bool→Set ℂ) {a b C₁ : ℝ} {χ : ℝ→ℝ}
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip (L t)
      (r t) (S t) (dlo t) (dhi t) (K t))
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ) :
    let nativeCarrier := ⋃ k, (d8StoppedContourSource E M k).closedSource
    ((nativeCarrier ∪ range (physicalMomentPoint a b χ)) ∪
        ⋃ tip, d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ) =
      (((nativeCarrier ∪ curvedCut b χ) ∪ ⋃ tip,actualOriginalVerticalDiskPiece E tip) ∪
        ⋃ tip, actualInternalAiryOffCutInterfaces (D tip) C₁ (E tip).ρ) := by
  intro nativeCarrier
  have h0 := actual_native_union_original_source_eq_cut_and_inside_vertical E M Lip hLip hTip hOut hEnds
  change nativeCarrier ∪ range (physicalMomentPoint a b χ) =
    (nativeCarrier ∪ curvedCut b χ) ∪ ⋃ tip, actualOriginalVerticalDiskPiece E tip at h0
  rw [h0]
  have hNative : nativeCarrier=(⋃ tip, d8StoppedCircleRayCarrier E tip)∪(⋃ bank,Lip bank) :=
    d8StoppedContour_closedSources_eq E M Lip hLip
  ext z
  constructor
  · rintro (hz|hz)
    · exact Or.inl hz
    · obtain ⟨tip,ht⟩ := mem_iUnion.mp hz
      have hb : ‖z-(E tip).chart.tip‖≤(E tip).ρ := by
        have h := d8InternalAirySectorInterfaces_subset_closedBall (D tip) ht
        simpa only [mem_closedBall,dist_eq_norm] using h
      rcases lt_or_eq_of_le hb with hOpen|hSphere
      · have hBall : z∈ball (E tip).chart.tip (E tip).ρ := by
          simpa only [mem_ball,dist_eq_norm] using hOpen
        have hI : z∈(curvedCut b χ ∪ d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ) ∩
            ball (E tip).chart.tip (E tip).ρ := ⟨Or.inr ht,hBall⟩
        rw [actual_internalAiry_offCut_interfaces_reduce_open_disk (D tip) (hAxis tip)] at hI
        rcases hI.1 with hK|hF
        · exact Or.inl (Or.inl (Or.inr hK))
        · exact Or.inr (mem_iUnion_of_mem tip hF)
      · have hNativePoint : z∈nativeCarrier := by
          rw [hNative]
          exact Or.inl (mem_iUnion_of_mem tip (Or.inl hSphere))
        exact Or.inl (Or.inl (Or.inl hNativePoint))
  · rintro (hz|hz)
    · exact Or.inl hz
    · obtain ⟨tip,ht⟩ := mem_iUnion.mp hz
      apply Or.inr
      apply mem_iUnion_of_mem tip
      rcases ht with hp|(hl|hr)
      · exact Or.inl (Or.inl hp)
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr hr)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_union_original_source_eq_cut_and_inside_vertical
#print axioms Nuttall.DeficitI.actual_stopped_bad_eq_augmented_physical_carrier
