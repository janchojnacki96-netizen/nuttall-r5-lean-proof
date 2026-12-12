import Nuttall.DeficitIActualRegularNativeForeignCircleContact
import Nuttall.DeficitIActualStoppedHAugmentedCarrier

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot

/-- At a regular height, a genuine augmented edge distinct from the
old K, the two old short verticals and the two native outward rays
misses the entire original physical source. This is a statement
about the exact old source and refined native labels, not an
assumption that the opened lips miss an abstract cut. -/
theorem actual_regular_augmented_edge_off_original_source
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ a b : ℝ) (χ : ℝ→ℝ) (marks : Set ℝ)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (j : D8AugmentedHeightParent E M R) {z : ℂ}
    (hK : j≠Sum.inr none)
    (hShort : ∀ tip : Bool, j≠Sum.inr (some (Sum.inl tip)))
    (hRay : ∀ (k : D8StoppedArcIndex E M R) (tip : Bool),
      k.1=Sum.inl (tip,Sum.inr none) → j≠Sum.inl k)
    (hRegular : z.im∉marks) :
    let T := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    (∀ i k, i≠k → ∀ v∈T i∩T k, v.im∈marks) →
    z∈T j → z∉range (physicalMomentPoint a b χ) := by
  intro T hContact hz hOrig
  rw [physicalMomentPoint_range_eq hEnds] at hOrig
  rcases hOrig with hCut|hUp
  · exact hRegular (hContact _ _ hK z ⟨hz,hCut⟩)
  have hForm : ∃ tip : Bool, ∃ t : ℝ, 0≤t ∧ z=(E tip).chart.tip+(E tip).o*(t:ℂ) := by
    rcases hUp.2 with hL|hU
    · refine ⟨false,-b-z.im,sub_nonneg.mpr hL,?_⟩
      rw [hTip false,hOut false]
      apply Complex.ext
      · simpa [Complex.add_re,Complex.mul_re,cartPoint_re] using hUp.1
      · simp [Complex.add_im,Complex.mul_im,cartPoint_im] <;> ring
    · refine ⟨true,z.im-b,sub_nonneg.mpr hU,?_⟩
      rw [hTip true,hOut true]
      apply Complex.ext
      · simpa [Complex.add_re,Complex.mul_re,cartPoint_re] using hUp.1
      · simp [Complex.add_im,Complex.mul_im,cartPoint_im] <;> ring
  obtain ⟨tip,t,ht,he⟩ := hForm
  by_cases htR : t≤(E tip).ρ
  · have hOld : z∈actualOriginalVerticalDiskPiece E tip := ⟨t,⟨ht,htR⟩,he.symm⟩
    exact hRegular (hContact _ _ (hShort tip) z ⟨hz,hOld⟩)
  · let parent : D8StoppedContourIndex D8StoppedLipParent := Sum.inl (tip,Sum.inr none)
    have hOld : z∈(d8StoppedContourSource E M parent).closedSource := by
      change z∈((E tip).analyticSource (Sum.inr none)).closedSource
      rw [(E tip).ray_closedSource]
      refine ⟨t-(E tip).ρ,sub_nonneg.mpr (le_of_not_ge htR),?_⟩
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
      rw [show (E tip).ρ+(t-(E tip).ρ)=t by ring]
      exact he.symm
    rw [← (d8StoppedArcParents E M R parent).carrier] at hOld
    obtain ⟨i,hi⟩ := mem_iUnion.mp hOld
    let k : D8StoppedArcIndex E M R := ⟨parent,i⟩
    exact hRegular (hContact _ _ (hRay k tip rfl) z ⟨hz,hi⟩)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_augmented_edge_off_original_source
