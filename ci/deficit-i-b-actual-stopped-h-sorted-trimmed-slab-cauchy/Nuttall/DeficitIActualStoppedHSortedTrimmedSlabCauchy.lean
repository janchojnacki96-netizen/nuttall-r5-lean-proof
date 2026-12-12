import Nuttall.DeficitIActualStoppedHSortedSlabBoundarySum
import Nuttall.DeficitIActualStoppedTrimmedStackWeightedResidue

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 3000000 in
/-- An actual trimmed slab Cauchy identity. Each face is the
extendFrom of the single literal stopped H on its own strict open
region; the same completed faces supply every edge contribution.
A slab either contains the selected pole or contributes zero.
No pole evaluation outside that slab's height window is used. -/
theorem actual_stopped_H_sorted_trimmed_slab_cauchy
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
    (if target.isSome then H pole else 0) =
      cauchyArcCauchyScale 1 *
        (graphHorizontal W α (X 0 α) (X (Fin.last (n+1)) α) -
         graphHorizontal W β (X 0 β) (X (Fin.last (n+1)) β) +
         Rᵢ (Fin.last n) - Lᵢ 0) + ∑ i : Fin n, native i := by
  intro carrier H W G Wᵢ Lᵢ Rᵢ native hOrd hJet hFib hLoc hBankL hBankR
    hInt hEdge hHere hElse
  classical
  have hY (y : ℝ) (hy : y∈Icc α β) : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hComp (i : Fin (n+1)) := actual_stopped_H_sorted_face_completion
    E Q F q p a b u h R₀ lam d ε ρ χ c ell M R D C₁ k X X₁ i hα hαβ hβ
    hOrd (fun e y hy => (hJet e y hy).1) hFib hLoc (hBankL i) (hBankR i)
  have hSide (i : Fin (n+1)) := physical_closed_height_band_face_weighted_flux_by_pole_location
    hαβ.le X X₁ X₂ G pole i (fun e y hy => (hJet e y (hY y hy)).1)
    (fun e y hy => (hJet e y (hY y hy)).2.continuousAt.continuousWithinAt)
    (fun e y hy => (hJet e y (hY y (Ioo_subset_Icc_self hy))).2)
    (fun y hy => hOrd y (hY y hy)) (hComp i).1 (hComp i).2.2.1
  have ht (i : Fin (n+1)) : physicalClosedBandFaceWeightedFlux X X₁ α β G pole i =
      if target=some i then (2*(Real.pi:ℂ)*I)*H pole else 0 := by
    by_cases he : target=some i
    · have hm := hHere i he
      rw [if_pos he, (hSide i).1 hm]
      rw [show G i pole=H pole from (hComp i).2.1 hm]
    · rw [if_neg he]
      exact (hSide i).2 (hElse i he)
  have hSum : (∑ i : Fin (n+1), physicalClosedBandFaceWeightedFlux X X₁ α β G pole i) =
      (2*(Real.pi:ℂ)*I)*(if target.isSome then H pole else 0) := by
    simp_rw [ht]
    cases target with
    | none => simp
    | some i =>
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hne
        simp [hne,Ne.symm hne]
      · simp
  have hScale : cauchyArcCauchyScale 1 * (2*(Real.pi:ℂ)*I) = 1 := by
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (2*(Real.pi:ℂ)*I) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
    unfold cauchyArcCauchyScale
    change 1 / ((((2*Real.pi : ℝ):ℂ))*I) * (2*(Real.pi:ℂ)*I) = 1
    push_cast
    rw [one_div,inv_mul_cancel₀ hI]
  have hAll := actual_stopped_H_sorted_slab_boundary_sum E Q F
    q p a b u h R₀ lam d ε ρ χ c ell M R D C₁ circle kind Hminus Δ pole k X X₁ G label start stop hαβ.le
    (fun y hy => hOrd y (hY y (by
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with rfl|rfl
      · exact ⟨le_rfl,hαβ.le⟩
      · exact ⟨hαβ.le,le_rfl⟩))) hInt (fun i => (hComp i).2.2.2) hEdge
  rwa [hSum,←mul_assoc,hScale,one_mul] at hAll

end
end Nuttall.DeficitI
