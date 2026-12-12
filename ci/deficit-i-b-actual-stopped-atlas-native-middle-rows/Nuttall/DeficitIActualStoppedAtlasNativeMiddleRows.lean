import Nuttall.DeficitIActualStoppedHMiddleOrdinaryGraphBanks
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitICauchyPhysicalNativeRefinement

namespace Nuttall.DeficitI
open Complex Set LensHorizontalOverlap LensPhysicalOrientation TruncatedDeformation
noncomputable section

/-- Each refined native central lane or splice remains on the
same actual joined physical graph all along its selected height
row. The union identity is only for the three graph parents of the
selected bank, not for an unrelated contour. -/
theorem actual_stopped_atlas_native_middle_row_coordinate
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (right : Bool) (splice : Option Bool)
    (hParent : j.1=Sum.inr (right,Sum.inr splice))
    {ρ stopL stopU : ℝ} {χ gL c gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z ρ Q.c₁ Q.C₁
      stopL stopU (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (hGraph : d8LipMiddleAbscissa rL u₀ gL c gU =
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ right)
    (X : ℝ→ℝ) {lo hi : ℝ}
    (hRow : ∀ t∈Ioo lo hi, cartPoint (X t) t∈
      (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource) :
    ∀ t∈Ioo lo hi, t∈Icc lL u₁ ∧ X t=d8ActualStoppedLensMiddleAbscissa E Q ρ χ right t := by
  intro t ht
  have hs := (d8StoppedArcParents E M R j.1).source_subset_parent j.2 (hRow t ht)
  rw [hParent] at hs
  have hw : cartPoint (X t) t ∈ (M right (Sum.inr splice)).closedSource := hs
  have hU : cartPoint (X t) t∈ ⋃ j : Option Bool, (M right (Sum.inr j)).closedSource :=
    mem_iUnion_of_mem splice hw
  rw [N.middle_closedSources_eq_graph G,hGraph] at hU
  obtain ⟨s,hs,he⟩ := hU
  have hY := congrArg Complex.im he
  simp only [graphPoint,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    mul_one,zero_mul,add_zero,zero_add,cartPoint_im] at hY
  subst s
  have hX := congrArg Complex.re he
  simp only [graphPoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
    mul_zero,zero_mul,sub_zero,add_zero,cartPoint_re] at hX
  exact ⟨hs,hX.symm⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_atlas_native_middle_row_coordinate
