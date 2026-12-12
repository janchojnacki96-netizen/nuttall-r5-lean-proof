import Nuttall.DeficitIActualCircleSortedGraphStrictSides
import Nuttall.DeficitIActualStoppedHExteriorRayOrdinaryBanks
import Nuttall.DeficitICauchyPhysicalNativeRefinement

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation
open scoped Topology
noncomputable section

/-- The selected native circle row of the height atlas stays on its
literal physical sphere for every height in the band. This is from
closed-source refinement, not just membership in the union carrier. -/
theorem actual_stopped_atlas_native_circle_row_sphere
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (tip : Bool) (i : Fin 24)
    (hParent : j.1=Sum.inl (tip,Sum.inl i))
    (X : ℝ→ℝ) {lo hi : ℝ}
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource) :
    ∀ t∈Ioo lo hi, ‖cartPoint (X t) t-(E tip).chart.tip‖=(E tip).ρ := by
  intro t ht
  have hs := (d8StoppedArcParents E M R j.1).source_subset_parent j.2 (hRow t ht)
  rw [hParent] at hs
  have hMem : cartPoint (X t) t∈((E tip).analyticSource (Sum.inl i)).closedSource := hs
  have hU : cartPoint (X t) t∈ ⋃ u : Fin 24, ((E tip).analyticSource (Sum.inl u)).closedSource :=
    mem_iUnion_of_mem i hMem
  rw [(E tip).circle_closedSources] at hU
  exact hU

/-- The same one native outgoing row is the constant physical line
through its actual attachment. A regular band excludes the exact
attachment height, hence all its active ray heights are strict. -/
theorem actual_stopped_atlas_native_ray_row_coordinate
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (tip : Bool)
    (hParent : j.1=Sum.inl (tip,Sum.inr none))
    (hOut : (E tip).o=if tip then I else -I)
    (X : ℝ→ℝ) {lo hi : ℝ}
    (hAttach : ((E tip).outRay 0).im ∉ Ioo lo hi)
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource) :
    ∀ t∈Ioo lo hi, X t=(E tip).chart.tip.re ∧
      (if tip then (E tip).chart.tip.im+(E tip).ρ<t
       else t<(E tip).chart.tip.im-(E tip).ρ) := by
  intro y hy
  have hs := (d8StoppedArcParents E M R j.1).source_subset_parent j.2 (hRow y hy)
  rw [hParent] at hs
  have hMem : cartPoint (X y) y∈((E tip).analyticSource (Sum.inr none)).closedSource := hs
  rw [(E tip).ray_closedSource] at hMem
  obtain ⟨t,ht,hEq⟩ := hMem
  have hp : 0<t := by
    refine lt_of_le_of_ne ht ?_
    intro h
    apply hAttach
    rw [←h] at hEq
    have he := congrArg Complex.im hEq
    rw [cartPoint_im] at he
    rwa [he]
  have hx := congrArg Complex.re hEq
  have hY := congrArg Complex.im hEq
  rw [cartPoint_re] at hx
  rw [cartPoint_im] at hY
  unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay at hx hY
  rw [hOut] at hx hY
  cases tip
  · simp only [Bool.false_eq_true,if_false,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,neg_zero,mul_neg,mul_one,zero_add,neg_one_mul] at hx hY
    refine ⟨by linarith only [hx],?_⟩
    change y < (E false).chart.tip.im-(E false).ρ
    linarith only [hY,hp]
  · simp only [if_true,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,mul_one,zero_add] at hx hY
    refine ⟨by linarith only [hx],?_⟩
    change (E true).chart.tip.im+(E true).ρ < y
    linarith only [hY,hp]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_atlas_native_circle_row_sphere
#print axioms Nuttall.DeficitI.actual_stopped_atlas_native_ray_row_coordinate
