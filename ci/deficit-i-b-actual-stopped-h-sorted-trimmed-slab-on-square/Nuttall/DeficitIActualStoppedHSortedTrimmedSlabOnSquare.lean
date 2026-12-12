import Nuttall.DeficitIActualStoppedHSortedSlabFrameWalls

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 3000000 in
theorem actual_stopped_H_sorted_trimmed_slab_cauchy_on_square
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) (T : ℝ) {n : ℕ}
    (X X₁ X₂ : Fin (n+2) → ℝ → ℝ) (label : Fin n → D8AugmentedHeightParent E M R)
    (start stop : Fin n → ℝ) {lo hi α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi)
    (target : Option (Fin (n+1))) :
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier E M R D C₁ b χ i
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell z).ofLp k
    let W := fun z => H z/(z-pole)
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
    (∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) →
    (∀ e y, y∈Ioo lo hi → HasDerivAt (X e) (X₁ e y) y ∧ HasDerivAt (X₁ e) (X₂ e y) y) →
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ e, z.re=X e z.im) →
    (∀ z, z.im∈Ioo lo hi → z∉carrier → AnalyticAt ℂ H z) →
    (∀ (i : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | X i.castSucc z.im < z.re}] (cartPoint (X i.castSucc y) y)) (𝓝 v)) →
    (∀ (i : Fin (n+1)) y, y∈Icc α β → ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re < X i.succ z.im}] (cartPoint (X i.succ y) y)) (𝓝 v)) →
    (∀ y ∈ ({α,β} : Set ℝ), IntervalIntegrable
      (fun t : ℝ => W (cartPoint t y)) volume (X 0 y) (X (Fin.last (n+1)) y)) →
    (∀ i : Fin n, cauchyArcCauchyScale 1 * (Rᵢ i.castSucc - Lᵢ i.succ) = native i) →
    (∀ i, target=some i → pole∈physicalHorizontalStripFace X α β i) →
    (∀ i, target≠some i → pole∉physicalClosedHorizontalStripFace X α β i) →
    (∀ y∈Ioo lo hi, X 0 y = -T) →
    (∀ y∈Ioo lo hi, X (Fin.last (n+1)) y = T) →
    (∀ y∈Icc α β, ContinuousAt H (cartPoint (-T) y) ∧ ContinuousAt H (cartPoint T y)) →
    IntervalIntegrable (fun y => W (cartPoint T y)*I) volume α β →
    IntervalIntegrable (fun y => W (cartPoint (-T) y)*I) volume α β →
    (if target.isSome then H pole else 0) =
      cauchyArcCauchyScale 1 *
        (graphHorizontal W α (-T) T - graphHorizontal W β (-T) T +
          (∫ y in α..β, W (cartPoint T y)*I-W (cartPoint (-T) y)*I)) +
        ∑ i : Fin n, native i := by
  intro carrier H W G Wᵢ Lᵢ Rᵢ native hOrd hJet hFib hLoc hBankL hBankR
    hInt hEdge hHere hElse hFirst hLast hC hIntR hIntL
  have hSlab := actual_stopped_H_sorted_trimmed_slab_cauchy
    E Q F q p a b u h R₀ lam d ε ρ χ c ell M R D C₁ circle kind Hminus Δ
    pole k X X₁ X₂ label start stop hα hαβ hβ target
    hOrd hJet hFib hLoc hBankL hBankR hInt hEdge hHere hElse
  obtain ⟨hR, hL⟩ := actual_stopped_H_sorted_slab_frame_walls_eq_literal
    E Q F q p a b u h R₀ lam d ε ρ χ c ell k pole T X X₁ hα hαβ hβ hFirst hLast
    (fun e y hy => (hJet e y hy).1) hOrd hC
  have hα' : α∈Ioo lo hi := ⟨hα, hαβ.trans hβ⟩
  have hβ' : β∈Ioo lo hi := ⟨hα.trans hαβ, hβ⟩
  change Rᵢ (Fin.last n) = (∫ y in α..β, W (cartPoint T y)*I) at hR
  change Lᵢ 0 = (∫ y in α..β, W (cartPoint (-T) y)*I) at hL
  change (if target.isSome then H pole else 0) =
      cauchyArcCauchyScale 1 *
        (graphHorizontal W α (X 0 α) (X (Fin.last (n+1)) α) -
         graphHorizontal W β (X 0 β) (X (Fin.last (n+1)) β) +
         Rᵢ (Fin.last n) - Lᵢ 0) + ∑ i : Fin n, native i at hSlab
  rw [hR,hL,hFirst α hα',hLast α hα',hFirst β hβ',hLast β hβ'] at hSlab
  rw [intervalIntegral.integral_sub hIntR hIntL]
  simpa only [add_sub_assoc] using hSlab

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_trimmed_slab_cauchy_on_square
