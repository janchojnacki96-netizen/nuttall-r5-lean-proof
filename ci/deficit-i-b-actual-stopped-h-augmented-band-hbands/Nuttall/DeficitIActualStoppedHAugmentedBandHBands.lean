import Nuttall.DeficitIActualStoppedHAugmentedBandAuxiliaryCommonBanks
import Nuttall.DeficitIActualStoppedHAugmentedBandNativeOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology BigOperators Interval Matrix
noncomputable section

/-- The exact hBands packet for the fixed-square finite-face
assembler. Genuine native banks are separate from all auxiliary
common banks, and only the native rows retain oriented Cauchy terms. -/
theorem actual_stopped_H_one_augmented_band_hBands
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
    (∀ i : Fin n, ∀ j, label i=Sum.inl j → ∀ y∈Icc α β, ∃ w e : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 e)) →
    (∀ i : Fin n, ∀ j, label i=Sum.inr j → ∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 v)) →
    (∀ i : Fin n, ∀ j, label i=Sum.inl j →
      cauchyArcCauchyScale 1 * (Rᵢ i.castSucc - Lᵢ i.succ) = native i) →
    (∀ y∈({α,β} : Set ℝ), IntervalIntegrable (fun t : ℝ => H (cartPoint t y)/(cartPoint t y-pole))
      volume (X 0 y) (X (Fin.last (n+1)) y)) →
    (∀ (f : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | X f.castSucc z.im < z.re}] (cartPoint (X f.castSucc y) y)) (𝓝 v)) ∧
    (∀ (f : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re < X f.succ z.im}] (cartPoint (X f.succ y) y)) (𝓝 v)) ∧
    (∀ y∈({α,β} : Set ℝ), IntervalIntegrable (fun t : ℝ => H (cartPoint t y)/(cartPoint t y-pole))
      volume (X 0 y) (X (Fin.last (n+1)) y)) ∧
    (∀ i : Fin n, cauchyArcCauchyScale 1 * (Rᵢ i.castSucc - Lᵢ i.succ) = native i) := by
  intro H G Wᵢ Lᵢ Rᵢ native hX hOrd hWall hNatOrd hAux hNat hCap
  have hBanks (i : Fin n) (y : ℝ) (hy : y∈Icc α β) : ∃ w e : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto H (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}] (cartPoint (X i.castSucc.succ y) y)) (𝓝 e) := by
    cases he : label i with
    | inl j => exact hNatOrd i j he y hy
    | inr j =>
      obtain ⟨v,hW,hE⟩ := hAux i j he y hy
      exact ⟨v,v,hW,hE⟩
  obtain ⟨hL,hR,hE⟩ := actual_stopped_H_sorted_slab_banks_and_edges_of_coherent_labels
    E Q F q p a b u h R₀ lam d ε ρ χ c ell M R circle kind Hminus Δ pole k
    X X₁ label start stop hαβ hX hOrd hWall hBanks hAux hNat
  exact ⟨hL,hR,hCap,hE⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_one_augmented_band_hBands
