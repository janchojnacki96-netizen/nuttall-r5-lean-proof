import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitIActualStoppedBandAttachFixedFrame

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation CurvedRoot
noncomputable section

set_option maxHeartbeats 2200000 in
/-- One true augmented regular band, with zero jets at both
fixed square walls and every interior label exactly the chosen
dependent physical row. The complete fibre is carried from the
checked actual sorted atlas. -/
theorem actual_augmented_sorted_height_band_attach_square_frame
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ) (T : ℝ) (hT : 0<T)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) {mark : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) mark) :
    let P := D8AugmentedHeightParent E M R
    let C := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    let carrier := ⋃ p : P, C p
    (∀ p q : P, p≠q → ∀ z∈C p∩C q, z.im∈mark) →
    (∀ z∈carrier, -T<z.re ∧ z.re<T) →
    ∀ rows : ∀ p : P, D8HeightBandArcRows (C p) lo hi,
    ∃ m : ℕ, ∃ ord : Fin m ≃ (Sigma fun p : P => Fin (rows p).count),
      let x : Fin m → ℝ → ℝ := fun i => (rows (ord i).1).X (ord i).2
      let x₁ : Fin m → ℝ → ℝ := fun i => (rows (ord i).1).X₁ (ord i).2
      let x₂ : Fin m → ℝ → ℝ := fun i => (rows (ord i).1).X₂ (ord i).2
      let X : Fin (m+2) → ℝ → ℝ := Fin.cons (fun _ : ℝ => -T) (Fin.snoc x (fun _ : ℝ => T))
      let X₁ : Fin (m+2) → ℝ → ℝ := Fin.cons (fun _ : ℝ => (0 : ℝ)) (Fin.snoc x₁ (fun _ : ℝ => (0 : ℝ)))
      let X₂ : Fin (m+2) → ℝ → ℝ := Fin.cons (fun _ : ℝ => (0 : ℝ)) (Fin.snoc x₂ (fun _ : ℝ => (0 : ℝ)))
      (∀ y, X 0 y = -T ∧ X (Fin.last (m+1)) y = T) ∧
      (∀ e y, y∈Ioo lo hi → HasDerivAt (X e) (X₁ e y) y ∧ HasDerivAt (X₁ e) (X₂ e y) y) ∧
      (∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) ∧
      (∀ i : Fin m, ∀ y∈Ioo lo hi, cartPoint (X i.castSucc.succ y) y∈C (ord i).1) ∧
      (∀ z∈carrier, z.im∈Ioo lo hi → ∃ e, z.re=X e z.im) := by
  intro P C carrier hContact hFrame rows
  obtain ⟨m,ord,hJet,hOrder,hFib⟩ :=
    actual_augmented_height_band_order_and_fibre E M R D C₁ b χ hAnchor hGap hContact rows
  let x : Fin m → ℝ → ℝ := fun i => (rows (ord i).1).X (ord i).2
  let x₁ : Fin m → ℝ → ℝ := fun i => (rows (ord i).1).X₁ (ord i).2
  let x₂ : Fin m → ℝ → ℝ := fun i => (rows (ord i).1).X₂ (ord i).2
  let xL : ℝ := -T
  let xR : ℝ := T
  let X : Fin (m+2) → ℝ → ℝ := Fin.cons (fun _ : ℝ => xL) (Fin.snoc x (fun _ : ℝ => xR))
  let X₁ : Fin (m+2) → ℝ → ℝ := Fin.cons (fun _ : ℝ => (0 : ℝ)) (Fin.snoc x₁ (fun _ : ℝ => (0 : ℝ)))
  let X₂ : Fin (m+2) → ℝ → ℝ := Fin.cons (fun _ : ℝ => (0 : ℝ)) (Fin.snoc x₂ (fun _ : ℝ => (0 : ℝ)))
  have hLR : xL<xR := by dsimp only [xL,xR]; linarith
  have hEnd : (Fin.last m).succ=Fin.last (m+1) := Fin.ext rfl
  have hZero : X 0=(fun _ => xL) := Fin.cons_zero _ _
  have hLast : X (Fin.last (m+1))=(fun _ => xR) := by
    rw [←hEnd]
    simp only [X,Fin.cons_succ,Fin.snoc_last]
  have hMid (i : Fin m) : X i.castSucc.succ = x i := by
    simp only [X,Fin.cons_succ,Fin.snoc_castSucc]
  have hWithin (i : Fin m) (y : ℝ) (hy : y∈Ioo lo hi) : xL<x i y ∧ x i y<xR := by
    have hp : cartPoint (x i y) y∈C (ord i).1 := (rows (ord i).1).point (ord i).2 y hy
    simpa only [cartPoint_re] using hFrame _ (mem_iUnion_of_mem (ord i).1 hp)
  have hFramedOrder : ∀ y∈Ioo lo hi, StrictMono (fun e => X e y) := by
    intro y hy
    let Y : Fin (m+1)→ℝ := Fin.snoc (fun i : Fin m => x i y) xR
    have hY : StrictMono Y := by
      intro e f hef
      rcases Fin.eq_castSucc_or_eq_last e with ⟨i,rfl⟩|rfl
      · rcases Fin.eq_castSucc_or_eq_last f with ⟨j,rfl⟩|rfl
        · simpa only [Y,Fin.snoc_castSucc] using (hOrder y hy) (show i<j from hef)
        · simpa only [Y,Fin.snoc_castSucc,Fin.snoc_last] using (hWithin i y hy).2
      · exact ((not_lt_of_ge (Fin.le_last f)) hef).elim
    have hLY (j : Fin (m+1)) : xL<Y j := by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩|rfl
      · simpa only [Y,Fin.snoc_castSucc] using (hWithin i y hy).1
      · simpa only [Y,Fin.snoc_last] using hLR
    have hEq : (fun e => X e y)=Fin.cons xL Y := by
      funext e
      by_cases he0 : e=0
      · rw [he0,hZero,Fin.cons_zero]
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero he0
      rw [Fin.cons_succ]
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩|rfl
      · simpa only [Y, Fin.snoc_castSucc] using (congrFun (hMid i) y)
      · simpa only [Y, Fin.snoc_last, hEnd] using (congrFun hLast y)
    rw [hEq]
    exact Fin.strictMono_cons.mpr ⟨hLY,hY⟩

  refine ⟨m,ord,fun y => ⟨congrFun hZero y,congrFun hLast y⟩,?_,hFramedOrder,?_,?_⟩
  · change ∀ e y, y∈Ioo lo hi →
      HasDerivAt (X e) (X₁ e y) y ∧ HasDerivAt (X₁ e) (X₂ e y) y
    intro e y hy
    by_cases he : e=0
    · subst e
      simp only [X,X₁,X₂,Fin.cons_zero]
      exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
    · obtain ⟨f,rfl⟩ := Fin.exists_succ_eq_of_ne_zero he
      rcases Fin.eq_castSucc_or_eq_last f with ⟨i,rfl⟩|rfl
      · simpa only [X,X₁,X₂,Fin.cons_succ,Fin.snoc_castSucc,x,x₁,x₂] using hJet i y hy
      · simp only [X,X₁,X₂,Fin.cons_succ,Fin.snoc_last]
        exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · intro i y hy
    change cartPoint (X i.castSucc.succ y) y∈C (ord i).1
    rw [hMid]
    exact (rows (ord i).1).point (ord i).2 y hy
  · intro z hz hy
    obtain ⟨i,hi,_⟩ := (hFib z hy).mp hz
    refine ⟨i.castSucc.succ,?_⟩
    change z.re=X i.castSucc.succ z.im
    rw [hMid]
    exact hi

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_augmented_sorted_height_band_attach_square_frame
