import Nuttall.DeficitIActualStoppedHSortedEdgeOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation LensCommonCollar
open scoped Topology Interval
noncomputable section

/-- On either genuine old short vertical, the exact sorted edge is
the constant real coordinate a throughout the regular band. The
ordinary west/east limits of the actual stopped H therefore cancel
in the same completed finite-face Cauchy flux. -/
theorem actual_stopped_H_sorted_short_original_vertical_flux_zero
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (k : Fin 2) {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {lo hi α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) (pole : ℂ) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp k
    let mid := i.castSucc.succ
    let G := fun j => extendFrom (physicalHorizontalStripFace X α β j) H
    (∀ y∈Ioo lo hi, X mid y=a) →
    (∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<a}] (cartPoint a y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | a<z.re}] (cartPoint a y)) (𝓝 v)) →
    graphUpward (fun z => G i.castSucc z/(z-pole)) α β (X mid) (X₁ mid) -
      graphUpward (fun z => G i.succ z/(z-pole)) α β (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0 := by
  intro H mid G hEq hBanks
  apply actual_stopped_H_sorted_artificial_edge_flux_zero
    E Q F q p a b u h R lam d ε ρ χ c ell k X X₁ i hαβ hX hO pole
  intro y hy
  have hY : y∈Ioo lo hi := ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  let w := cartPoint a y
  have him : Tendsto Complex.im (𝓝 w) (𝓝 y) := by
    simpa only [w,cartPoint_im] using (Complex.continuous_im.continuousAt.tendsto :
      Tendsto Complex.im (𝓝 w) (𝓝 w.im))
  have hXnear : ∀ᶠ z in 𝓝 w, X mid z.im=a :=
    (him.eventually (Ioo_mem_nhds hY.1 hY.2)).mono (fun z hz => hEq z.im hz)
  have hW : 𝓝[{z : ℂ | z.re<X mid z.im}] w ≤ 𝓝[{z : ℂ | z.re<a}] w := by
    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hXnear.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | z.re<X mid z.im}] w, z.re<X mid z.im)] with z hz hf
    change z.re<a
    simpa only [hz] using hf
  have hE : 𝓝[{z : ℂ | X mid z.im<z.re}] w ≤ 𝓝[{z : ℂ | a<z.re}] w := by
    refine le_inf nhdsWithin_le_nhds ?_
    rw [Filter.le_principal_iff]
    filter_upwards [hXnear.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | X mid z.im<z.re}] w, X mid z.im<z.re)] with z hz hf
    change a<z.re
    simpa only [hz] using hf
  obtain ⟨v,h₁,h₂⟩ := hBanks y hy
  rw [show X i.castSucc.succ y=a from hEq y hY]
  exact ⟨v,h₁.mono_left hW,h₂.mono_left hE⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_short_original_vertical_flux_zero
