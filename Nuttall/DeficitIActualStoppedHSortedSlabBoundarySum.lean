import Nuttall.DeficitIActualStoppedHSortedFaceCompletion
import Nuttall.DeficitIActualNativeSortedFragmentTrimmedFaceFlux

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Sum the closed-face Cauchy boundaries of one actual trimmed
sorted slab. The caps become the same full-frame literal H
integrals, frame walls remain, artificial edges disappear, and each
native edge becomes a literal trimmed D9 source integral. An actual
face receipt cannot be replaced by H's arbitrary value at a seam. -/
theorem actual_stopped_H_sorted_slab_boundary_sum
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) (G : Fin (n+1) → ℂ → ℂ)
    (label : Fin n → D8AugmentedHeightParent E M R)
    (start stop : Fin n → ℝ) {α β : ℝ} (hAB : α ≤ β) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell z).ofLp k
    let W := fun z => H z/(z-pole)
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
    (∀ y ∈ ({α,β} : Set ℝ), StrictMono (fun e => X e y)) →
    (∀ y ∈ ({α,β} : Set ℝ), IntervalIntegrable
      (fun t : ℝ => W (cartPoint t y)) volume (X 0 y) (X (Fin.last (n+1)) y)) →
    (∀ i, EqOn (G i) H
      {z ∈ physicalClosedHorizontalStripFace X α β i |
        X i.castSucc z.im < z.re ∧ z.re < X i.succ z.im}) →
    (∀ i : Fin n, cauchyArcCauchyScale 1 * (Rᵢ i.castSucc - Lᵢ i.succ) = native i) →
    cauchyArcCauchyScale 1 * (∑ i : Fin (n+1), physicalClosedBandFaceWeightedFlux X X₁ α β G pole i) =
      cauchyArcCauchyScale 1 *
        (graphHorizontal W α (X 0 α) (X (Fin.last (n+1)) α) -
         graphHorizontal W β (X 0 β) (X (Fin.last (n+1)) β) +
         Rᵢ (Fin.last n) - Lᵢ 0) + ∑ i : Fin n, native i := by
  intro H W Wᵢ Lᵢ Rᵢ native hOrd hIntegrable hHorizontal hEdge
  classical
  have hCap (y : ℝ) (hy : y ∈ ({α,β} : Set ℝ)) (hyAB : y ∈ Icc α β) :
      (∑ i : Fin (n+1), graphHorizontal (Wᵢ i) y (X i.castSucc y) (X i.succ y)) =
      graphHorizontal W y (X 0 y) (X (Fin.last (n+1)) y) := by
    let f : ℝ → ℂ := fun t => W (cartPoint t y)
    have hOne (i : Fin (n+1)) :
        graphHorizontal (Wᵢ i) y (X i.castSucc y) (X i.succ y) =
        ∫ t in X i.castSucc y..X i.succ y, f t := by
      have hlt : X i.castSucc y < X i.succ y := by
        apply hOrd y hy
        change i.val < i.val+1
        omega
      unfold graphHorizontal
      apply intervalIntegral.integral_congr_ae
      have hOff : ∀ᵐ t : ℝ ∂volume, t ≠ X i.succ y := by
        rw [ae_iff]
        have he : {t : ℝ | ¬ t ≠ X i.succ y} = {X i.succ y} := by ext t; simp
        rw [he,measure_singleton]
      filter_upwards [hOff] with t hne ht
      have ht' : t ∈ Ioc (X i.castSucc y) (X i.succ y) := by
        simpa only [uIoc_of_le hlt.le] using ht
      have htr : t < X i.succ y := lt_of_le_of_ne ht'.2 hne
      have hP : cartPoint t y ∈ physicalClosedHorizontalStripFace X α β i := by
        change (cartPoint t y).im ∈ Icc α β ∧
          (cartPoint t y).re ∈ Icc (X i.castSucc (cartPoint t y).im) (X i.succ (cartPoint t y).im)
        simpa only [cartPoint_re,cartPoint_im] using And.intro hyAB
          (show t ∈ Icc (X i.castSucc y) (X i.succ y) from ⟨ht'.1.le,ht'.2⟩)
      have he := hHorizontal i (show cartPoint t y ∈ _ from ⟨hP,by
        simpa only [cartPoint_re,cartPoint_im] using And.intro ht'.1 htr⟩)
      have hCart : cartPoint t y = (t:ℂ)+(y:ℂ)*I := by unfold cartPoint; ring
      rw [←hCart]
      exact congrArg (fun v : ℂ => v/(cartPoint t y-pole)) he
    let x : ℕ → ℝ := fun t => if h : t < n+2 then X ⟨t,h⟩ y else X (Fin.last (n+1)) y
    have hx (i : Fin (n+1)) : x i.val = X i.castSucc y ∧ x (i.val+1) = X i.succ y := by
      have h₁ : i.val < n+2 := by omega
      have h₂ : i.val+1 < n+2 := by omega
      exact ⟨dif_pos h₁,dif_pos h₂⟩
    have h0 : x 0 = X 0 y := dif_pos (by omega)
    have hLast : x (n+1) = X (Fin.last (n+1)) y := dif_pos (by omega)
    have hInt (i : ℕ) (hi : i < n+1) : IntervalIntegrable f volume (x i) (x (i+1)) := by
      let j : Fin (n+1) := ⟨i,hi⟩
      have h₁ : X 0 y ≤ X j.castSucc y := (hOrd y hy).monotone (Fin.zero_le _)
      have h₂ : X j.succ y ≤ X (Fin.last (n+1)) y := (hOrd y hy).monotone (Fin.le_last _)
      have h₃ : X j.castSucc y ≤ X j.succ y := (hOrd y hy).monotone (by
        change i ≤ i+1
        omega)
      rw [(hx j).1,(hx j).2]
      exact (hIntegrable y hy).mono_set (by
        rw [uIcc_of_le h₃,uIcc_of_le (h₁.trans (h₃.trans h₂))]
        exact Icc_subset_Icc h₁ h₂)
    calc
      _ = ∑ i : Fin (n+1), ∫ t in x i.val..x (i.val+1), f t := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(hx i).1,(hx i).2]
        exact hOne i
      _ = ∑ i ∈ Finset.range (n+1), ∫ t in x i..x (i+1), f t :=
        (Finset.sum_range (n:=n+1) (fun i : ℕ => ∫ t in x i..x (i+1), f t)).symm
      _ = _ := by
        rw [graphFlux_sum_adjacent_intervals f x (n+1) hInt,h0,hLast]
        unfold graphHorizontal
        apply intervalIntegral.integral_congr
        intro t _
        have hCart : cartPoint t y = (t:ℂ)+(y:ℂ)*I := by unfold cartPoint; ring
        change f t = W ((t:ℂ)+(y:ℂ)*I)
        rw [←hCart] <;> rfl
  have hY : α ≤ β := hAB
  have hA := hCap α (by simp) (show α ∈ Icc α β from ⟨le_rfl,hY⟩)
  have hB := hCap β (by simp) (show β ∈ Icc α β from ⟨hY,le_rfl⟩)
  have hLR : (∑ i : Fin (n+1), Rᵢ i) - (∑ i : Fin (n+1), Lᵢ i) =
      Rᵢ (Fin.last n) - Lᵢ 0 + (∑ i : Fin n, (Rᵢ i.castSucc - Lᵢ i.succ)) := by
    rw [Fin.sum_univ_castSucc Rᵢ,Fin.sum_univ_succ Lᵢ,Finset.sum_sub_distrib]
    ring
  have hFlux : (∑ i : Fin (n+1), physicalClosedBandFaceWeightedFlux X X₁ α β G pole i) =
      (graphHorizontal W α (X 0 α) (X (Fin.last (n+1)) α) -
       graphHorizontal W β (X 0 β) (X (Fin.last (n+1)) β) +
       Rᵢ (Fin.last n) - Lᵢ 0) + (∑ i : Fin n, (Rᵢ i.castSucc - Lᵢ i.succ)) := by
    change (∑ i : Fin (n+1),
      (graphHorizontal (Wᵢ i) α (X i.castSucc α) (X i.succ α) -
      graphHorizontal (Wᵢ i) β (X i.castSucc β) (X i.succ β) + Rᵢ i - Lᵢ i)) = _
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hA,hB]
    calc
      _ = (graphHorizontal W α (X 0 α) (X (Fin.last (n+1)) α) -
          graphHorizontal W β (X 0 β) (X (Fin.last (n+1)) β)) +
          ((∑ i : Fin (n+1), Rᵢ i) - ∑ i : Fin (n+1), Lᵢ i) := by ring
      _ = _ := by rw [hLR, Finset.sum_sub_distrib]; ring
  rw [hFlux,mul_add,Finset.mul_sum]
  exact congrArg (fun v : ℂ => _ + v) (Finset.sum_congr rfl (fun i _ => hEdge i))

end
end Nuttall.DeficitI
