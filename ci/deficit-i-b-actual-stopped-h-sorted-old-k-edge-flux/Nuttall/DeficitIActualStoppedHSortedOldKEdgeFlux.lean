import Nuttall.DeficitIActualKSortedStrictSideFilters
import Nuttall.DeficitIActualStoppedHSortedEdgeOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot LensCommonCollar
open HomogeneousRow OuterLog SzegoLocalTubeBound PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot
open LensHorizontalOverlap JumpAlgebra
open scoped Topology Interval
noncomputable section

/-- The old physical cut contributes zero to the sorted Cauchy sum
when the two checked physical ordinary K banks have the same row.
This uses the same stopped H, including inside the Airy disks, and
never substitutes the assigned value on the old cut. -/
theorem actual_stopped_H_sorted_old_K_edge_flux_zero
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (k : Fin 2) {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {lo hi α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) (pole : ℂ) :
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let mid := i.castSucc.succ
    let G := fun j => extendFrom (physicalHorizontalStripFace X α β j) (fun z => (H z).ofLp k)
    (∀ y∈Ioo lo hi, X mid y=χ y) →
    (∀ y∈Icc α β, y∈Ioo (-b) b ∧ a<χ y) →
    (∀ y∈Icc α β, ∃ v : Row2,
      Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] (cartPoint (χ y) y)) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] (cartPoint (χ y) y)) (𝓝 v)) →
    graphUpward (fun z => G i.castSucc z/(z-pole)) α β (X mid) (X₁ mid) -
      graphUpward (fun z => G i.succ z/(z-pole)) α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by
  intro H mid G hEq hGeom hBanks
  apply actual_stopped_H_sorted_artificial_edge_flux_zero
    E Q F q p a b u h R lam d ε ρ χ c ell k X X₁ i hαβ hX hO pole
  intro y hy
  have hY : y∈Ioo lo hi := ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hNear : X mid =ᶠ[𝓝 y] χ := by
    filter_upwards [Ioo_mem_nhds hY.1 hY.2] with t ht
    exact hEq t ht
  obtain ⟨hW,hE⟩ := actual_K_sorted_strict_side_filters (X:=X mid)
    (Swest:={z : ℂ | z.re<X mid z.im}) (Seast:={z : ℂ | X mid z.im<z.re})
    (hGeom y hy).1 (hGeom y hy).2 hNear (fun _ hz => hz) (fun _ hz => hz)
  obtain ⟨v,hVw,hVe⟩ := hBanks y hy
  have hEval : Tendsto (fun row : Row2 => row k) (𝓝 v) (𝓝 (v k)) :=
    (continuous_apply k).continuousAt
  refine ⟨v k, ?_, ?_⟩
  · rw [show X i.castSucc.succ y=χ y from hEq y hY]
    exact (hEval.comp hVw).mono_left hW
  · rw [show X i.castSucc.succ y=χ y from hEq y hY]
    exact (hEval.comp hVe).mono_left hE

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_old_K_edge_flux_zero
