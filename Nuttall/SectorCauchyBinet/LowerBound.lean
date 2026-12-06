import Nuttall.SectorCauchyBinet.Path

namespace Nuttall

open scoped BigOperators
open Matrix Finset

/-- Keep a chosen nonnegative summand in Cauchy–Binet. -/
theorem sector_selected_product_det_ge {n m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ)
    (row col : Fin n → Fin m)
    (hX : ∀ s : Finset (Fin m), ∀ hs : s.card=n,
      0 ≤ (X.submatrix row (s.orderEmbOfFin hs)).det)
    (hY : ∀ s : Finset (Fin m), ∀ hs : s.card=n,
      0 ≤ (Y.submatrix (s.orderEmbOfFin hs) col).det)
    (s : Finset (Fin m)) (hs : s.card=n) :
    (X.submatrix row (s.orderEmbOfFin hs)).det *
      (Y.submatrix (s.orderEmbOfFin hs) col).det ≤ ((X*Y).submatrix row col).det := by
  classical
  let A := X.submatrix row (id : Fin m → Fin m)
  let B := Y.submatrix (id : Fin m → Fin m) col
  have E : A*B = (X*Y).submatrix row col := by
    ext i j
    simp [A,B,Matrix.mul_apply,Matrix.submatrix]
  let S := (Finset.univ : Finset (Fin m)).powersetCard n
  let T (u : Finset (Fin m)) :=
    if hu : u.card = n then
      (X.submatrix row (u.orderEmbOfFin hu)).det*(Y.submatrix (u.orderEmbOfFin hu) col).det
    else 0
  have HC : ((X*Y).submatrix row col).det = ∑ u ∈ S, T u := by
    rw [← E,CatalanSun.CauchyBinet.det_mul_eq_sum_minors]
    rfl
  have H (u : Finset (Fin m)) (hu : u∈S) : 0≤T u := by
    have hc : u.card=n := (Finset.mem_powersetCard.mp hu).2
    simpa [T,hc] using mul_nonneg (hX u hc) (hY u hc)
  have hm : s∈S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩
  rw [HC]
  simpa only [T,dite_eq_left hs] using Finset.single_le_sum H hm

/-- Multiplication keeps the lower bound along any one prescribed
ordered path through its Cauchy–Binet expansion. -/
theorem sectorMatrixPrefix_det_ge_pathProduct {n m : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k (row col : Fin n → Fin m), StrictMono row → StrictMono col →
      0 ≤ ((M k).submatrix row col).det)
    (path : ℕ → Fin n → Fin m) (hp : ∀ k, StrictMono (path k)) :
    ∀ k, (∀ (row col : Fin n → Fin m), StrictMono row → StrictMono col →
      0 ≤ ((sectorMatrixPrefix M k).submatrix row col).det) ∧
      (∏ j ∈ Finset.range k, ((M j).submatrix (path j) (path (j+1))).det) ≤
        ((sectorMatrixPrefix M k).submatrix (path 0) (path k)).det := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro r c hr hc
      rw [sectorMatrixPrefix,sector_identity_minor_det r c hr hc]
      split_ifs <;> norm_num
    · simp [sectorMatrixPrefix,sector_identity_minor_det _ _ (hp 0) (hp 0)]
  | succ k ih =>
    rw [sectorMatrixPrefix]
    have HX (r : Fin n → Fin m) (hr : StrictMono r) (s : Finset (Fin m)) (hs : s.card=n) :=
      ih.1 r _ hr (s.orderEmbOfFin hs).strictMono
    have HY (c : Fin n → Fin m) (hc : StrictMono c) (s : Finset (Fin m)) (hs : s.card=n) :=
      hM k _ c (s.orderEmbOfFin hs).strictMono hc
    constructor
    · intro r c hr hc
      exact (sector_selected_product_det_sign _ _ r c (HX r hr) (HY c hc)).1
    · obtain ⟨s,hs,He⟩ := sector_ordered_intermediate_index (path k) (hp k)
      rw [Finset.prod_range_succ]
      apply (mul_le_mul_of_nonneg_right ih.2 (hM k _ _ (hp k) (hp (k+1)))).trans
      have H := sector_selected_product_det_ge (sectorMatrixPrefix M k) (M k)
        (path 0) (path (k+1)) (HX _ (hp 0)) (HY _ (hp (k+1))) s hs
      simpa only [He] using H

/-- A stationary path with unit steps after K preserves an explicit
positive lower bound uniformly in the length of the product. -/
theorem sectorMatrixPrefix_det_uniform_of_stationary_path {n m : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k (row col : Fin n → Fin m), StrictMono row → StrictMono col →
      0 ≤ ((M k).submatrix row col).det)
    (path : ℕ → Fin n → Fin m) (hp : ∀ k, StrictMono (path k)) (K : ℕ)
    (hstay : ∀ k ≥ K, path k = path K)
    (hone : ∀ k ≥ K, ((M k).submatrix (path K) (path K)).det = 1)
    (hstart : ∀ k < K, 0 < ((M k).submatrix (path k) (path (k+1))).det) :
    ∃ c : ℝ, 0 < c ∧ ∀ k ≥ K, c ≤ ((sectorMatrixPrefix M k).submatrix (path 0) (path K)).det := by
  let step (j : ℕ) := ((M j).submatrix (path j) (path (j+1))).det
  let c := ∏ j ∈ Finset.range K, step j
  have HC : 0 < c := Finset.prod_pos fun i hi => hstart i (Finset.mem_range.mp hi)
  have H (k : ℕ) (hk : K ≤ k) : (∏ j ∈ Finset.range k, step j) = c := by
    induction hk with
    | refl => rfl
    | @step k hk ih =>
      rw [Finset.prod_range_succ, ih]
      have E : step k = 1 := by
        dsimp only [step]
        rw [hstay k hk,hstay (k+1) (Nat.le_trans hk (Nat.le_succ k)),hone k hk]
      rw [E,mul_one]
  refine ⟨c,HC,?_⟩
  intro k hk
  have h := (sectorMatrixPrefix_det_ge_pathProduct M hM path hp k).2
  change (∏ j ∈ Finset.range k, step j) ≤ _ at h
  rwa [H k hk,hstay k hk] at h

#print axioms sectorMatrixPrefix_det_uniform_of_stationary_path

end Nuttall
