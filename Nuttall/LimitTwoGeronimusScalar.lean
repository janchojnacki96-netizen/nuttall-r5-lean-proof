import Nuttall.LimitTwoGeronimusSigns

namespace Nuttall.LimitTwo

open scoped Matrix BigOperators

private theorem det_mulVec_first_col (A : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (u : Fin (q+1) → ℝ) :
    (A.updateCol 0 (A *ᵥ u)).det = u 0 * A.det := by
  have h : (A *ᵥ u) = (fun k => ∑ i, (u i) • A k i) := by
    funext k
    simp only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
  rw [h]
  exact Matrix.det_updateCol_sum A 0 u

private theorem det_mulVec_first_col_supported (A : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (u : Fin (q+1) → ℝ) (hu : ∀ i : Fin q, (A *ᵥ u) i.succ = 0) :
    (A.updateCol 0 (A *ᵥ u)).det =
      (A *ᵥ u) 0 * (A.submatrix Fin.succ Fin.succ).det := by
  let B := A.updateCol 0 (A *ᵥ u)
  have hsub : B.submatrix Fin.succ Fin.succ = A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [B, Matrix.submatrix_apply, Fin.succ_ne_zero]
  have hcol (i : Fin q) : B i.succ 0 = 0 := by
    simpa [B] using hu i
  change B.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hcol, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero, hsub]
  simp [B]

/-- Determinant formula for the scalar in (7.2), before the integration
indices and Wronskian signs are substituted. The determinant in the
denominator is that of the unshifted moment matrix with row and
column zero deleted, i.e. the tuple of moments shifted by two. -/
theorem geronimus_scalar_eq_determinant_ratio (h : ℕ → ℝ) {q : ℕ}
    (c : Fin q → ℝ) (C : Fin (q+1) → ℝ)
    (hc : ∀ i < q, momentPair h (i+1) c = if i = 0 then 1 else 0)
    (hC : ∀ i < q+1, momentPair h (i+1) C = if i = 0 then 1 else 0)
    (hd : columnDifference c C 0 ≠ 0)
    (hnz : (Matrix.of (fun i j : Fin q => h (i.val+j.val+2))).det ≠ 0) :
    momentPair h 0 (columnDifference c C) / columnDifference c C 0 =
      (Matrix.of (fun i j : Fin (q+1) => h (i.val+j.val))).det /
        (Matrix.of (fun i j : Fin q => h (i.val+j.val+2))).det := by
  let d := columnDifference c C
  let u : Fin (q+1) → ℝ := fun i => d i / d 0
  let A : Matrix (Fin (q+1)) (Fin (q+1)) ℝ := Matrix.of fun i j => h (i.val+j.val)
  have h0 : u 0 = 1 := div_self hd
  have E (i : Fin (q+1)) : (A *ᵥ u) i = momentPair h i.val d / d 0 := by
    simp only [A, u, Matrix.mulVec, dotProduct, Matrix.of_apply, momentPair]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have htail (i : Fin q) : (A *ᵥ u) i.succ = 0 := by
    rw [E, Fin.val_succ]
    have H : momentPair h (i.val+1) d =
        momentPair h (i.val+1) C - momentPair h (i.val+1) c := by
      rw [← momentPair_appendZero h (i.val+1) c]
      simp [d, momentPair, columnDifference, mul_sub, Finset.sum_sub_distrib]
    rw [H, hC _ (by omega), hc _ i.isLt, sub_self, zero_div]
  have hminor : A.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j : Fin q => h (i.val+j.val+2)) := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
    rw [show i.val+1+(j.val+1) = i.val+j.val+2 by omega]
  have H := (det_mulVec_first_col A u).symm.trans
    (det_mulVec_first_col_supported A u htail)
  rw [h0, one_mul, E, Fin.val_zero, hminor] at H
  exact (eq_div_iff hnz).mpr H.symm

#print axioms geronimus_scalar_eq_determinant_ratio

end Nuttall.LimitTwo
