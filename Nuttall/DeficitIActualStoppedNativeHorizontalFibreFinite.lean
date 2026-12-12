import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitI
open Complex Set MeasureTheory TruncatedDeformation
open scoped Topology
noncomputable section

set_option maxHeartbeats 1000000 in
/-- At an actual native event height, the closed stopped carrier
has finitely many physical abscissae on the whole horizontal line.
Finite native parameter fibres are enough: all bounded children
already have closed parametrized images; the two unbounded physical
rays contribute at most one abscissa each, including their entry. -/
theorem actual_stopped_native_closed_horizontal_fibre_finite
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ tip : Bool, (E tip).o=if tip then I else -I) (y : ℝ) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    (∀ j, ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' ({y}:Set ℝ)).Finite) →
    ({x : ℝ | cartPoint x y∈⋃ j, (A j).closedSource}).Finite := by
  intro RR A hF
  let Z (j : D8StoppedArcIndex E M R) : Set ℝ := {x | cartPoint x y∈(A j).closedSource}
  have hReduced (j : D8StoppedArcIndex E M R)
      (hIm : (A j).closedSource=(A j).point '' (A j).support) : (Z j).Finite := by
    apply ((hF j).image (fun s => ((A j).point s).re)).subset
    intro x hx
    change cartPoint x y∈(A j).closedSource at hx
    rw [hIm] at hx
    obtain ⟨s,hs,he⟩ := hx
    refine ⟨s,⟨hs,?_⟩,?_⟩
    · change ((A j).point s).im∈({y}:Set ℝ)
      rw [he,cartPoint_im]
      exact mem_singleton y
    · change ((A j).point s).re = x
      rw [he,cartPoint_re]
  have hEach (j : D8StoppedArcIndex E M R) : (Z j).Finite := by
    rcases j with ⟨p,i⟩
    rcases p with ⟨tip,g⟩|⟨bank,g⟩
    · rcases g with k|k
      · apply hReduced
        change ((E tip).analyticSource (Sum.inl k)).closedSource=
          ((E tip).analyticSource (Sum.inl k)).point '' ((E tip).analyticSource (Sum.inl k)).support
        rw [(E tip).analyticSource_closedSource,(E tip).analyticSource_support,
          Set.image_congr ((E tip).analyticSource_point (Sum.inl k))]
        exact (isCompact_Icc.image_of_continuousOn ((E tip).cellFinite k).continuousOn).isClosed.closure_eq
      · cases k with
        | some k =>
          apply hReduced
          change ((E tip).analyticSource (Sum.inr (some k))).closedSource=
            ((E tip).analyticSource (Sum.inr (some k))).point '' ((E tip).analyticSource (Sum.inr (some k))).support
          rw [(E tip).analyticSource_closedSource,(E tip).analyticSource_support,
            Set.image_congr ((E tip).analyticSource_point (Sum.inr (some k)))]
          exact (isCompact_Icc.image_of_continuousOn (((E tip).collar k).finiteData.continuousOn)).isClosed.closure_eq
        | none =>
          apply (finite_singleton (E tip).chart.tip.re).subset
          intro x hx
          change cartPoint x y∈((E tip).analyticSource (Sum.inr none)).closedSource at hx
          rw [(E tip).analyticSource_closedSource] at hx
          have hLine : closure ((E tip).point (Sum.inr none) '' (E tip).support (Sum.inr none)) ⊆
              {z : ℂ | z.re=(E tip).chart.tip.re} := by
            apply closure_minimal _ (isClosed_eq Complex.continuous_re continuous_const)
            rintro z ⟨s,hs,rfl⟩
            change ((E tip).outRay s).re=(E tip).chart.tip.re
            cases tip <;> simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,
              Complex.add_re,Complex.mul_re,Complex.mul_im]
          have he : (cartPoint x y).re=(E tip).chart.tip.re := hLine hx
          simpa only [cartPoint_re,Set.mem_singleton_iff] using he
    · apply hReduced
      let C := (R bank g).cells.source i
      let U := (R bank g).chart i
      change C.closedSource=C.point '' C.support
      unfold CauchyAnalyticSource.closedSource
      rw [U.support]
      have hC : ContinuousOn C.point (Icc 0 (R bank g).length) :=
        U.shortData.toFiniteArcData.continuousOn.congr (fun s hs =>
          U.point (show s ∈ C.support from U.support.symm ▸ hs))
      exact (isCompact_Icc.image_of_continuousOn hC).isClosed.closure_eq
  have hZ : {x : ℝ | cartPoint x y∈⋃ j, (A j).closedSource}=⋃ j, Z j := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Z]
    rfl
  rw [hZ]
  exact Set.finite_iUnion hEach

/-- Add the original curved K-and-vertical Mellin source, which
contributes at most one point. This is the deterministic a.e.
horizontal exclusion used in common slice limits. -/
theorem actual_stopped_native_source_horizontal_ae_clear
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ tip : Bool, (E tip).o=if tip then I else -I)
    (a b y : ℝ) (χ : ℝ→ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    (∀ j, ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' ({y}:Set ℝ)).Finite) →
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      cartPoint x y∉(⋃ j, (A j).closedSource) ∪ range (physicalMomentPoint a b χ) := by
  intro A hF
  let B := {x : ℝ | cartPoint x y∈⋃ j, (A j).closedSource}
  have hB : B.Finite := actual_stopped_native_closed_horizontal_fibre_finite E M R hOut y hF
  let p := physicalMomentPoint a b χ
  let T := {x : ℝ | cartPoint x y∈range p}
  have hT : T.Finite := by
    apply (finite_singleton (p y).re).subset
    intro x hx
    obtain ⟨s,hs⟩ := hx
    have hIm : (p s).im=s := by unfold p physicalMomentPoint; split <;> exact cartPoint_im _ _
    have he := congrArg Complex.im hs
    rw [hIm,cartPoint_im] at he
    subst s
    exact mem_singleton_iff.mpr (by simpa only [cartPoint_re] using (congrArg Complex.re hs).symm)
  rw [ae_iff]
  simp only [not_not]
  change volume (B∪T)=0
  exact (hB.union hT).measure_zero (volume : Measure ℝ)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_closed_horizontal_fibre_finite
#print axioms Nuttall.DeficitI.actual_stopped_native_source_horizontal_ae_clear
