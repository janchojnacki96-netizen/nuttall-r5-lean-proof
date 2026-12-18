import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitICauchyLensEndpointCarrier

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation CurvedRoot

/-- At a regular height the exact native circle index (if present)
is the only possible circle parent through that point, including
opposite-tip circles. This also supplies the strict lower/upper
disk guard when disjointness is already known non-strictly. -/
theorem actual_regular_native_excludes_foreign_circle
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ) (marks : Set ℝ)
    (j : D8StoppedArcIndex E M R) (tip : Bool) {z : ℂ}
    (hNo : ∀ c : Fin 24, j.1≠Sum.inl (tip,Sum.inl c)) (hY : z.im∉marks) :
    let T := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    (∀ p q, p≠q → ∀ v∈T p∩T q, v.im∈marks) →
    z∈T (Sum.inl j) →
    (E tip).ρ≤‖z-(E tip).chart.tip‖ →
    (E tip).ρ<‖z-(E tip).chart.tip‖ := by
  intro T hContact hz hOut
  refine lt_of_le_of_ne hOut ?_
  intro he
  have hs : z∈{w : ℂ | ‖w-(E tip).chart.tip‖=(E tip).ρ} := he.symm
  rw [← (E tip).circle_closedSources] at hs
  obtain ⟨c,hc⟩ := mem_iUnion.mp hs
  let parent : D8StoppedContourIndex D8StoppedLipParent := Sum.inl (tip,Sum.inl c)
  have hc' : z∈(d8StoppedContourSource E M parent).closedSource := hc
  rw [← (d8StoppedArcParents E M R parent).carrier] at hc'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc'
  let k : D8StoppedArcIndex E M R := ⟨parent,i⟩
  have hneq : (Sum.inl j : D8AugmentedHeightParent E M R) ≠ Sum.inl k := by
    intro hj
    exact hNo c (congrArg Sigma.fst (Sum.inl.inj hj))
  exact hY (hContact _ _ hneq z ⟨hz,hi⟩)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_native_excludes_foreign_circle
