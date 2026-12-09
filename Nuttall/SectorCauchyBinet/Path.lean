import Nuttall.SectorCauchyBinet.Bridge

namespace Nuttall

open Matrix Finset

/-- An ordered minor of the identity is 1 on the same ordered set and
0 on distinct sets. -/
theorem sector_identity_minor_det {n m : ℕ} (row col : Fin n → Fin m)
    (hr : StrictMono row) (hc : StrictMono col) :
    ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix row col).det =
      if row=col then 1 else 0 := by
  classical
  by_cases H : row=col
  · subst col
    rw [if_pos rfl]
    have E : (1 : Matrix (Fin m) (Fin m) ℝ).submatrix row row = 1 := by
      ext i j
      simp [Matrix.submatrix_apply,Matrix.one_apply,hr.injective.eq_iff]
    rw [E,Matrix.det_one]
  · rw [if_neg H]
    let s := (univ : Finset (Fin n)).image row
    have hs : s.card=n := by simp [s,Finset.card_image_of_injective _ hr.injective]
    have hex : ∃ j, col j ∉ s := by
      by_contra! hall
      have ha := Finset.orderEmbOfFin_unique hs
        (fun i => Finset.mem_image_of_mem row (Finset.mem_univ i)) hr
      have hb := Finset.orderEmbOfFin_unique hs hall hc
      exact H (ha.trans hb.symm)
    obtain ⟨j,hj⟩ := hex
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have hj' : row i ≠ col j := by
      intro he
      apply hj
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he⟩
    simp [Matrix.submatrix_apply,Matrix.one_apply,hj']

/-- The order embedding of the image recovers the original strictly
increasing index list, making a prescribed path usable in Cauchy--Binet. -/
theorem sector_ordered_intermediate_index {n m : ℕ} (p : Fin n → Fin m)
    (hp : StrictMono p) :
    ∃ (s : Finset (Fin m)) (hs : s.card=n), (s.orderEmbOfFin hs : Fin n → Fin m)=p := by
  classical
  let s := (univ : Finset (Fin n)).image p
  have hs : s.card=n := by simp [s,Finset.card_image_of_injective _ hp.injective]
  exact ⟨s,hs,(Finset.orderEmbOfFin_unique hs
    (fun i => Finset.mem_image_of_mem p (Finset.mem_univ i)) hp).symm⟩

/-- Finite prefix products, with the factor order matching the
intermediate index path. -/
def sectorMatrixPrefix {m : ℕ} (M : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | k+1 => sectorMatrixPrefix M k*M k

theorem sectorMatrixPrefix_det_sign {n m : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k (row col : Fin n → Fin m), StrictMono row → StrictMono col →
      0 ≤ ((M k).submatrix row col).det)
    (path : ℕ → Fin n → Fin m) (hp : ∀ k, StrictMono (path k))
    (hpos : ∀ k, 0 < ((M k).submatrix (path k) (path (k+1))).det) :
    ∀ k, (∀ (row col : Fin n → Fin m), StrictMono row → StrictMono col →
      0 ≤ ((sectorMatrixPrefix M k).submatrix row col).det) ∧
      0 < ((sectorMatrixPrefix M k).submatrix (path 0) (path k)).det := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro r c hr hc
      rw [sectorMatrixPrefix,sector_identity_minor_det r c hr hc]
      split_ifs <;> norm_num
    · simp [sectorMatrixPrefix,sector_identity_minor_det _ _ (hp 0) (hp 0)]
  | succ k ih =>
    have H (r c : Fin n → Fin m) (hr : StrictMono r) (hc : StrictMono c) :=
      sector_selected_product_det_sign (sectorMatrixPrefix M k) (M k) r c
        (fun s hs => ih.1 r _ hr (s.orderEmbOfFin hs).strictMono)
        (fun s hs => hM k _ c (s.orderEmbOfFin hs).strictMono hc)
    rw [sectorMatrixPrefix]
    refine ⟨fun r c hr hc => (H r c hr hc).1,?_⟩
    obtain ⟨s,hs,he⟩ := sector_ordered_intermediate_index (path k) (hp k)
    apply (H (path 0) (path (k+1)) (hp 0) (hp (k+1))).2
    exact ⟨s,hs,by simpa only [he] using ih.2,by simpa only [he] using hpos k⟩

#print axioms sectorMatrixPrefix_det_sign

end Nuttall
