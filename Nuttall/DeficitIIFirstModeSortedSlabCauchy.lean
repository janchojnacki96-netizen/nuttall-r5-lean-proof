import Nuttall.DeficitIIFirstModeSortedFaceCompletion
import Nuttall.DeficitIActualStoppedHSortedTrimmedSlabOnSquare

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology BigOperators Interval Matrix

noncomputable section

set_option maxHeartbeats 2500000 in
/-- Sum the closed-face Cauchy boundaries of one actual trimmed
sorted slab. The caps become the same full-frame literal H
integrals, frame walls remain, artificial edges disappear, and each
native edge becomes a literal trimmed D9 source integral. An actual
face receipt cannot be replaced by H's arbitrary value at a seam. -/
theorem firstMode_sorted_slab_boundary_sum
    (H : ℂ → ℂ) (E : Bool → CauchyLensEndpointAssemblyData) (b : ℝ)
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
  intro W Wᵢ Lᵢ Rᵢ native hOrd hIntegrable hHorizontal hEdge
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


set_option maxHeartbeats 3000000 in
/-- An actual trimmed slab Cauchy identity. Each face is the
extendFrom of the single literal stopped H on its own strict open
region; the same completed faces supply every edge contribution.
A slab either contains the selected pole or contributes zero.
No pole evaluation outside that slab's height window is used. -/
theorem firstMode_sorted_trimmed_slab_cauchy
    (H : ℂ → ℂ) (E : Bool → CauchyLensEndpointAssemblyData) (b : ℝ)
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
  intro carrier W G Wᵢ Lᵢ Rᵢ native hOrd hJet hFib hLoc hBankL hBankR
    hInt hEdge hHere hElse
  classical
  have hY (y : ℝ) (hy : y∈Icc α β) : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hComp (i : Fin (n+1)) := firstMode_sorted_face_completion_of_literal_row
    H carrier X X₁ i hα hαβ hβ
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
  have hAll := firstMode_sorted_slab_boundary_sum H E b M R D C₁ circle kind Hminus Δ pole k X X₁ G label start stop hαβ.le
    (fun y hy => hOrd y (hY y (by
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with rfl|rfl
      · exact ⟨le_rfl,hαβ.le⟩
      · exact ⟨hαβ.le,le_rfl⟩))) hInt (fun i => (hComp i).2.2.2) hEdge
  rwa [hSum,←mul_assoc,hScale,one_mul] at hAll


theorem firstMode_sorted_slab_frame_walls_eq_literal
    (H : ℂ → ℂ) (pole : ℂ) (T : ℝ) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) {lo hi α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hFirst : ∀ y∈Ioo lo hi, X 0 y = -T)
    (hLast : ∀ y∈Ioo lo hi, X (Fin.last (n+1)) y = T)
    (hJet : ∀ e y, y∈Ioo lo hi → HasDerivAt (X e) (X₁ e y) y)
    (hO : ∀ t∈Ioo lo hi, StrictMono (fun e => X e t)) :
    let W := fun z => H z/(z-pole)
    let G := fun i : Fin (n+1) => extendFrom (physicalHorizontalStripFace X α β i) H
    (∀ y∈Icc α β, ContinuousAt H (cartPoint (-T) y) ∧ ContinuousAt H (cartPoint T y)) →
    graphUpward (fun z => G (Fin.last n) z/(z-pole)) α β
        (X (Fin.last n).succ) (X₁ (Fin.last n).succ) =
      (∫ y in α..β, W (cartPoint T y)*I) ∧
    graphUpward (fun z => G 0 z/(z-pole)) α β (X (0 : Fin (n+1)).castSucc)
        (X₁ (0 : Fin (n+1)).castSucc) =
      (∫ y in α..β, W (cartPoint (-T) y)*I) := by
  intro W G hC
  have hY (y : ℝ) (hy : y∈Icc α β) : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hXL : (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) := Fin.ext rfl
  have hXR : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
  have hZero (e : Fin (n+2)) (u : ℝ) (he : ∀ y∈Ioo lo hi, X e y=u)
      (y : ℝ) (hy : y∈Icc α β) : X₁ e y=0 := by
    have hNear : X e =ᶠ[𝓝 y] (fun _ : ℝ => u) := by
      filter_upwards [Ioo_mem_nhds (hY y hy).1 (hY y hy).2] with t ht
      exact he t ht
    have hZ : HasDerivAt (X e) 0 y :=
      (hasDerivAt_const y u).congr_of_eventuallyEq hNear
    exact (hJet e y (hY y hy)).unique hZ
  have hX (e : Fin (n+2)) : ContinuousOn (X e) (Icc α β) :=
    fun y hy => (hJet e y (hY y hy)).continuousAt.continuousWithinAt
  have hWidth (i : Fin (n+1)) (y : ℝ) (hy : y∈Icc α β) :
      X i.castSucc y<X i.succ y :=
    hO y (hY y hy) (show i.castSucc < i.succ from by change i.val < i.val+1; omega)
  have hG_R (y : ℝ) (hy : y∈Icc α β) : G (Fin.last n) (cartPoint T y)=H (cartPoint T y) := by
    let P := cartPoint T y
    have hz : P∈physicalClosedHorizontalStripFace X α β (Fin.last n) := by
      have hx : X (Fin.last n).succ y=T := by rw [hXR]; exact hLast y (hY y hy)
      have hLE := (hWidth (Fin.last n) y hy).le
      rw [hx] at hLE
      change P.im∈Icc α β ∧ P.re∈Icc (X (Fin.last n).castSucc P.im) (X (Fin.last n).succ P.im)
      simpa only [P,cartPoint_re,cartPoint_im,hx] using And.intro hy
        (show T∈Icc (X (Fin.last n).castSucc y) T from ⟨hLE,le_rfl⟩)
    exact extendFrom_eq (physical_closed_band_face_subset_closure X hαβ _
      (hX _) (hX _) (hWidth _) hz) ((hC y hy).2.continuousWithinAt)
  have hG_L (y : ℝ) (hy : y∈Icc α β) : G 0 (cartPoint (-T) y)=H (cartPoint (-T) y) := by
    let P := cartPoint (-T) y
    have hz : P∈physicalClosedHorizontalStripFace X α β (0 : Fin (n+1)) := by
      have hx : X (0 : Fin (n+1)).castSucc y = -T := by rw [hXL]; exact hFirst y (hY y hy)
      have hLE := (hWidth (0 : Fin (n+1)) y hy).le
      rw [hx] at hLE
      change P.im∈Icc α β ∧ P.re∈Icc (X (0 : Fin (n+1)).castSucc P.im) (X (0 : Fin (n+1)).succ P.im)
      simpa only [P,cartPoint_re,cartPoint_im,hx] using And.intro hy
        (show -T∈Icc (-T) (X (0 : Fin (n+1)).succ y) from ⟨le_rfl,hLE⟩)
    exact extendFrom_eq (physical_closed_band_face_subset_closure X hαβ _
      (hX _) (hX _) (hWidth _) hz) ((hC y hy).1.continuousWithinAt)
  have hCart (x y : ℝ) : cartPoint x y=(x:ℂ)+(y:ℂ)*I := by unfold cartPoint; ring
  constructor
  · unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc α β := by simpa only [uIcc_of_le hαβ.le] using hy
    simp only [hXR,hLast y (hY y hy'),hZero _ T hLast y hy',Complex.ofReal_zero,zero_add]
    rw [← hCart T y]
    change I*(G (Fin.last n) (cartPoint T y)/(cartPoint T y-pole))=_
    rw [hG_R y hy']
    exact mul_comm _ _
  · unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc α β := by simpa only [uIcc_of_le hαβ.le] using hy
    simp only [hXL,hFirst y (hY y hy'),hZero _ (-T) hFirst y hy',Complex.ofReal_zero,zero_add]
    rw [← hCart (-T) y]
    change I*(G 0 (cartPoint (-T) y)/(cartPoint (-T) y-pole))=_
    rw [hG_L y hy']
    exact mul_comm _ _


set_option maxHeartbeats 3000000 in
theorem firstMode_sorted_trimmed_slab_cauchy_on_square
    (H : ℂ → ℂ) (E : Bool → CauchyLensEndpointAssemblyData) (b : ℝ)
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
  intro carrier W G Wᵢ Lᵢ Rᵢ native hOrd hJet hFib hLoc hBankL hBankR
    hInt hEdge hHere hElse hFirst hLast hC hIntR hIntL
  have hSlab := firstMode_sorted_trimmed_slab_cauchy
    H E b M R D C₁ circle kind Hminus Δ
    pole k X X₁ X₂ label start stop hα hαβ hβ target
    hOrd hJet hFib hLoc hBankL hBankR hInt hEdge hHere hElse
  obtain ⟨hR, hL⟩ := firstMode_sorted_slab_frame_walls_eq_literal
    H pole T X X₁ hα hαβ hβ hFirst hLast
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
end Nuttall.DeficitII
