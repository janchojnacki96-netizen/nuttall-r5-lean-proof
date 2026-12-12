import Nuttall.DeficitIActualStoppedHSortedEdgeOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology BigOperators Interval Matrix
noncomputable section

/-- Produce both exact face banks and its edge identity from one
coherent physical witness for each row of one actual trimmed slab.
True native edges retain the actual oriented jump, while the other
finite rows cancel by a common ambient side completion. -/
theorem actual_stopped_H_sorted_slab_banks_and_edges_of_coherent_labels
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) (label : Fin n → D8AugmentedHeightParent E M R)
    (start stop : Fin n → ℝ) {α β : ℝ} (hαβ : α < β) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell z).ofLp k
    let G := fun i : Fin (n+1) => extendFrom (physicalHorizontalStripFace X α β i) H
    let Wᵢ := fun (i : Fin (n+1)) z => G i z/(z-pole)
    let Lᵢ := fun i : Fin (n+1) => graphUpward (Wᵢ i) α β (X i.castSucc) (X₁ i.castSucc)
    let Rᵢ := fun i : Fin (n+1) => graphUpward (Wᵢ i) α β (X i.succ) (X₁ i.succ)
    let native := fun i : Fin n =>
      match label i with
      | Sum.inl j =>
        let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
        let o := d8StoppedContourOrientation circle kind j.1
        ∫ s in start i..stop i, cauchyArcCauchyScale (o:ℂ) *
           (A.tangent s/(A.point s-pole)) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
      | Sum.inr _ => 0
    (∀ e, ContinuousOn (X e) (Icc α β)) →
    (∀ y∈Icc α β, StrictMono (fun e => X e y)) →
    (∀ y∈Icc α β, ContinuousAt H (cartPoint (X 0 y) y) ∧
      ContinuousAt H (cartPoint (X (Fin.last (n+1)) y) y)) →
    (∀ i : Fin n, ∀ y∈Icc α β, ∃ w e : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 e)) →
    (∀ i : Fin n, ∀ j, label i=Sum.inr j → ∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 v)) →
    (∀ i : Fin n, ∀ j, label i=Sum.inl j →
      cauchyArcCauchyScale 1 * (Rᵢ i.castSucc - Lᵢ i.succ) = native i) →
    (∀ (f : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | X f.castSucc z.im < z.re}] (cartPoint (X f.castSucc y) y)) (𝓝 v)) ∧
    (∀ (f : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re < X f.succ z.im}] (cartPoint (X f.succ y) y)) (𝓝 v)) ∧
    (∀ i : Fin n, cauchyArcCauchyScale 1 * (Rᵢ i.castSucc - Lᵢ i.succ) = native i) := by
  intro H G Wᵢ Lᵢ Rᵢ native hX hOrd hWall hBanks hAux hNative
  have hInterior (e : Fin (n+2)) (h₀ : e≠0) (h₁ : e≠Fin.last (n+1)) :
      ∃ i : Fin n, i.castSucc.succ=e := by
    have hzero : e.val≠0 := fun he => h₀ (Fin.ext he)
    have hlast : e.val≠n+1 := fun he => h₁ (Fin.ext he)
    let i : Fin n := ⟨e.val-1, by omega⟩
    exact ⟨i,Fin.ext (by change e.val-1+1=e.val; omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro f y hy
    by_cases h0 : f.castSucc = 0
    · rw [h0]
      exact ⟨H _, (hWall y hy).1.tendsto.mono_left nhdsWithin_le_nhds⟩
    · have h1 : f.castSucc ≠ Fin.last (n+1) := by
        intro he
        have h := congrArg Fin.val he
        change f.val=n+1 at h
        omega
      obtain ⟨i,hi⟩ := hInterior f.castSucc h0 h1
      obtain ⟨w,e,hw,he⟩ := hBanks i y hy
      rw [←hi]
      exact ⟨e,he⟩
  · intro f y hy
    by_cases h1 : f.succ = Fin.last (n+1)
    · rw [h1]
      exact ⟨H _, (hWall y hy).2.tendsto.mono_left nhdsWithin_le_nhds⟩
    · have h0 : f.succ ≠ 0 := by
        intro he
        have h := congrArg Fin.val he
        change f.val+1=0 at h
        omega
      obtain ⟨i,hi⟩ := hInterior f.succ h0 h1
      obtain ⟨w,e,hw,he⟩ := hBanks i y hy
      rw [←hi]
      exact ⟨w,hw⟩
  · intro i
    cases htag : label i with
    | inl j => exact hNative i j htag
    | inr j =>
      have hEq := actual_stopped_H_sorted_artificial_edge_flux_zero
        E Q F q p a b u h R₀ lam d ε ρ χ c ell k X X₁ i hαβ hX hOrd pole (hAux i j htag)
      change Rᵢ i.castSucc - Lᵢ i.succ = 0 at hEq
      rw [hEq,mul_zero]
      simp only [native,htag]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_slab_banks_and_edges_of_coherent_labels
