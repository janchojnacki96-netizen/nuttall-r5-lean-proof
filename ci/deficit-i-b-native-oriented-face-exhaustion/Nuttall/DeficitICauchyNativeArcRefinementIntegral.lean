import Nuttall.DeficitICauchyNativeOrientedParentIntegral
import Nuttall.DeficitICauchyActualNativeRefinementConstructors

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

/-- D's exact native refinement pulls back to a partition of the
literal parent arclength interval. Carrier equality gives coverage
only after certified injectivity of the same parent parameter; the
finite native contacts give null overlaps, not a guessed order. -/
theorem nativeArcRefinement_parameter_partition
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (hCont : ContinuousOn W.parentPoint (Icc 0 W.parentLength))
    (hInj : InjOn W.parentPoint (Icc 0 W.parentLength)) :
    let K : Fin W.cells.count → Set ℝ := fun i => Icc (W.start i) (W.start i+W.length)
    (⋃ i, K i)=Icc 0 W.parentLength ∧ Pairwise (fun i j => AEDisjoint (volume : Measure ℝ) (K i) (K j)) := by
  intro K
  have hSub (i : Fin W.cells.count) : K i ⊆ Icc 0 W.parentLength := by
    intro x hx
    have hi := (W.chart i).boundedParameterInterval
    exact ⟨hi.1.trans hx.1,hx.2.trans hi.2⟩
  have hImg (i : Fin W.cells.count) :
      (W.cells.source i).closedSource = W.parentPoint '' K i := by
    have hEq : (W.cells.source i).point '' (W.cells.source i).support =
        W.parentPoint '' K i := by
      ext z
      constructor
      · rintro ⟨s,hs,rfl⟩
        have hI : s ∈ Icc 0 W.length := (W.chart i).support ▸ hs
        exact ⟨W.start i+s,⟨by linarith [hI.1],by linarith [hI.2]⟩,
          ((W.chart i).point hs).symm⟩
      · rintro ⟨t,ht,rfl⟩
        have hs : t-W.start i ∈ (W.cells.source i).support := by
          rw [(W.chart i).support]
          exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
        refine ⟨t-W.start i,hs,?_⟩
        rw [(W.chart i).point hs]
        change W.parentPoint (W.start i+(t-W.start i)) = W.parentPoint t
        rw [show W.start i+(t-W.start i)=t by ring]
    rw [CauchyAnalyticSource.closedSource,hEq]
    exact ((isCompact_Icc.image_of_continuousOn (hCont.mono (hSub i))).isClosed).closure_eq
  have hCover : (⋃ i, K i)=Icc 0 W.parentLength := by
    apply Subset.antisymm (iUnion_subset hSub)
    intro t ht
    have hT : W.parentPoint t ∈ A.closedSource := by
      rw [← W.parentCarrier]
      exact mem_image_of_mem _ ht
    rw [← W.cells.carrier] at hT
    obtain ⟨i,hi⟩ := mem_iUnion.mp hT
    rw [hImg i] at hi
    obtain ⟨s,hs,hEq⟩ := hi
    have hst := hInj (hSub i hs) ht hEq
    exact mem_iUnion_of_mem i (hst ▸ hs)
  refine ⟨hCover,?_⟩
  intro i j hij
  have hFinite : (K i ∩ K j).Finite := by
    apply Set.Finite.of_finite_image (f:=W.parentPoint)
    · apply (W.cells.finiteContacts i j hij).subset
      rintro z ⟨s,hs,rfl⟩
      rw [hImg i,hImg j]
      exact ⟨mem_image_of_mem _ hs.1,mem_image_of_mem _ hs.2⟩
    · exact hInj.mono (fun t ht => hSub i ht.1)
  exact hFinite.measure_zero _

theorem nativeArcRefinement_sum_cauchy_apply_eq_parent
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (hCont : ContinuousOn W.parentPoint (Icc 0 W.parentLength))
    (hInj : InjOn W.parentPoint (Icc 0 W.parentLength))
    (σ : ℂ) (F : ℂ→ℂ) (z : ℂ) (f : Fin W.cells.count → CauchyArcL2)
    (hf : ∀ i, ∀ᵐ s ∂volume.restrict (W.cells.source i).support,
      f i s=F ((W.cells.source i).point s))
    (hInt : IntegrableOn (nativeParentCauchyIntegrand σ W.parentPoint W.parentTangent F z)
      (Icc 0 W.parentLength)) :
    (∑ i, (W.cells.source i).apply σ (f i) z) =
      ∫ t in Icc 0 W.parentLength, nativeParentCauchyIntegrand σ W.parentPoint W.parentTangent F z t := by
  let K : Fin W.cells.count → Set ℝ := fun i => Icc (W.start i) (W.start i+W.length)
  let g := nativeParentCauchyIntegrand σ W.parentPoint W.parentTangent F z
  obtain ⟨hCover,hDisj⟩ := nativeArcRefinement_parameter_partition W hCont hInj
  have hCov : (⋃ i, K i)=Icc 0 W.parentLength := hCover
  have hOne (i : Fin W.cells.count) :
      (W.cells.source i).apply σ (f i) z = ∫ t in K i, g t :=
    nativeCell_cauchy_apply_eq_parent_interval (W.chart i) σ (f i) F z (hf i)
  have hUni : IntegrableOn g (⋃ i, K i) := by rw [hCov]; exact hInt
  have hSum : (∫ t in ⋃ i, K i, g t) =
      ∑' i : Fin W.cells.count, ∫ t in K i, g t :=
    integral_iUnion_ae (ι:=Fin W.cells.count) (f:=g)
      (fun i => (measurableSet_Icc : MeasurableSet (K i)).nullMeasurableSet) hDisj hUni
  calc
    _ = ∑ i : Fin W.cells.count, ∫ t in K i, g t :=
      Finset.sum_congr rfl (fun i _ => hOne i)
    _ = ∑' i : Fin W.cells.count, ∫ t in K i, g t := by rw [tsum_fintype]
    _ = _ := by rw [← hSum,hCov]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.nativeArcRefinement_parameter_partition
#print axioms Nuttall.DeficitI.nativeArcRefinement_sum_cauchy_apply_eq_parent
