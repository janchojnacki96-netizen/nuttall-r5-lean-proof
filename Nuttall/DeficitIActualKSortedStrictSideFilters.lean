import Nuttall.DeficitIActualStoppedHUpperKCommonOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog SzegoLocalTubeBound PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot
open LensCommonCollar LensHorizontalOverlap JumpAlgebra
open scoped Topology

/-- The sorted height-graph half-neighborhoods of the true K row refine
the literal ordinary physical banks. This also applies to any narrowed
open face and does not use the assigned value on the cut. -/
theorem actual_K_sorted_strict_side_filters
    {a b y : ℝ} {χ X : ℝ → ℝ} {Swest Seast : Set ℂ}
    (hy : y ∈ Ioo (-b) b) (ha : a < χ y)
    (hX : X =ᶠ[𝓝 y] χ)
    (hWest : ∀ z ∈ Swest, z.re < X z.im)
    (hEast : ∀ z ∈ Seast, X z.im < z.re) :
    𝓝[Swest] (cartPoint (χ y) y) ≤ 𝓝[betweenCuts a b χ] (cartPoint (χ y) y) ∧
    𝓝[Seast] (cartPoint (χ y) y) ≤ 𝓝[rightPatch a b χ] (cartPoint (χ y) y) := by
  let k := cartPoint (χ y) y
  have him : Tendsto Complex.im (𝓝 k) (𝓝 y) := by
    simpa only [k, cartPoint_im] using ((Complex.continuous_im.continuousAt :
      ContinuousAt Complex.im k).tendsto)
  have hyNear : ∀ᶠ z in 𝓝 k, z.im ∈ Ioo (-b) b :=
    him.eventually (Ioo_mem_nhds hy.1 hy.2)
  have hXNear : ∀ᶠ z in 𝓝 k, X z.im = χ z.im := him.eventually hX
  have hre : ∀ᶠ z in 𝓝 k, a < z.re := by
    have hr : Tendsto Complex.re (𝓝 k) (𝓝 (χ y)) := by
      simpa only [k, cartPoint_re] using ((Complex.continuous_re.continuousAt :
        ContinuousAt Complex.re k).tendsto)
    exact hr.eventually (Ioi_mem_nhds ha)
  change 𝓝[Swest] k ≤ 𝓝[betweenCuts a b χ] k ∧
    𝓝[Seast] k ≤ 𝓝[rightPatch a b χ] k
  constructor
  · refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hyNear.filter_mono nhdsWithin_le_nhds,
      hre.filter_mono nhdsWithin_le_nhds, hXNear.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[Swest] k, z ∈ Swest)] with z hz hza hxe hzs
    have hlt := hWest z hzs
    rw [hxe] at hlt
    simp only [betweenCuts, mem_setOf_eq]
    aesop
  · refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hyNear.filter_mono nhdsWithin_le_nhds,
      hre.filter_mono nhdsWithin_le_nhds, hXNear.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[Seast] k, z ∈ Seast)] with z hz hza hxe hzs
    have hlt := hEast z hzs
    rw [hxe] at hlt
    simp only [rightPatch, mem_setOf_eq]
    aesop

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_sorted_strict_side_filters
