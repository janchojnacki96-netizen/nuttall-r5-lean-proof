import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Mathlib.Order.Filter.Finite

namespace Nuttall.DeficitI
open Complex Set Filter
open scoped Topology
noncomputable section

/-- In an ordinary physical neighborhood of an active sorted edge,
no *other* row of the augmented contour can enter. This includes a
different height branch of the very same native parent/source. -/
theorem actual_augmented_sorted_height_edge_locally_isolated
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ)
    {m : ℕ} (X : Fin m → ℝ → ℝ) (i : Fin m)
    {lo hi : ℝ} {w : ℂ} (hy : w.im ∈ Ioo lo hi) (hw : w.re = X i w.im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrder : ∀ y∈Ioo lo hi, StrictMono (fun j => X j y)) :
    let carrier := ⋃ p, d8AugmentedHeightParentCarrier E M R D C₁ b χ p
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    ∀ᶠ z : ℂ in 𝓝 w, z.im∈Ioo lo hi ∧ (z∈carrier → z.re=X i z.im) := by
  intro carrier hFibre
  have hI : ContinuousAt Complex.im w := Complex.continuous_im.continuousAt
  have hR : ContinuousAt Complex.re w := Complex.continuous_re.continuousAt
  have hYC : ∀ᶠ z : ℂ in 𝓝 w, z.im∈Ioo lo hi :=
    hI.eventually (Ioo_mem_nhds hy.1 hy.2)
  have hEach (j : Fin m) : ∀ᶠ z : ℂ in 𝓝 w, z.re=X j z.im → j=i := by
    by_cases hji : j=i
    · exact Eventually.of_forall (fun _ _ => hji)
    · have hne : w.re≠X j w.im := by
        rw [hw]
        exact fun h => hji ((hOrder w.im hy).injective h).symm
      have hX : ContinuousAt (X j ∘ Complex.im) w :=
        ((hCont j w.im hy).continuousAt (Ioo_mem_nhds hy.1 hy.2)).comp hI
      have hD : ContinuousAt (fun z : ℂ => z.re - X j z.im) w := hR.sub hX
      have hN : ∀ᶠ z : ℂ in 𝓝 w, z.re - X j z.im ≠ 0 :=
        hD.eventually ((isOpen_ne continuous_id continuous_const).mem_nhds (sub_ne_zero.mpr hne))
      exact hN.mono (fun z hz h => (hz (sub_eq_zero.mpr h)).elim)
  have hAll : ∀ᶠ z : ℂ in 𝓝 w, ∀ j, z.re=X j z.im → j=i :=
    Filter.eventually_all.mpr hEach
  filter_upwards [hYC,hAll] with z hz hAllz
  refine ⟨hz,?_⟩
  intro hzC
  obtain ⟨j,hj⟩ := hFibre z hzC hz
  rw [hAllz j hj] at hj
  exact hj

end
end Nuttall.DeficitI
