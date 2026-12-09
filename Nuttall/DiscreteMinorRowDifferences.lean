import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Nuttall

open scoped BigOperators

private def discretePredecessorMatrix (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of (fun i j => if j.val+1=i.val then 1 else 0)

private theorem discretePredecessor_mul_zero {k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (j : Fin (k+1)) :
    (discretePredecessorMatrix k * A) 0 j = 0 := by
  simp [Matrix.mul_apply, discretePredecessorMatrix]

private theorem discretePredecessor_mul_succ {k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (i : Fin k) (j : Fin (k+1)) :
    (discretePredecessorMatrix k * A) i.succ j = A i.castSucc j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
  · simp [discretePredecessorMatrix]
  · intro l _ hl
    have H : l.val+1 ≠ i.succ.val := by
      intro he
      apply hl
      apply Fin.ext
      change l.val+1 = i.val+1 at he
      change l.val = i.val
      exact Nat.add_right_cancel he
    change (if l.val+1 = i.succ.val then (1:ℝ) else 0)*A l j = 0
    rw [if_neg H, zero_mul]
  · simp

private theorem discreteRowDifference_det (k : ℕ) :
    ((1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)-discretePredecessorMatrix k).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp [discretePredecessorMatrix, Matrix.sub_apply]
  · intro i j hij
    change i.val < j.val at hij
    have hne : i ≠ j := by
      intro he
      subst j
      exact (lt_irrefl _ hij)
    have H : j.val+1 ≠ i.val := by omega
    simp [discretePredecessorMatrix, Matrix.sub_apply, Matrix.one_apply_ne hne,H]

/-- Successive row subtraction has determinant one. With a first column
consisting of ones, its other columns become the forward differences. -/
theorem det_first_column_one_eq_det_adjacent_rows {k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hA : ∀ i, A i 0 = 1) :
    A.det =
      (Matrix.of (fun i j : Fin k => A i.succ j.succ - A i.castSucc j.succ)).det := by
  let T := (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)-discretePredecessorMatrix k
  have he : (T*A).det = A.det := by
    rw [Matrix.det_mul, discreteRowDifference_det, one_mul]
  have h0 : ∀ j, (T*A) 0 j = A 0 j := by
    intro j
    simp [T, sub_mul, Matrix.sub_apply, discretePredecessor_mul_zero]
  have hs : ∀ (i : Fin k) (j : Fin (k+1)), (T*A) i.succ j =
      A i.succ j-A i.castSucc j := by
    intro i j
    simp [T, sub_mul, Matrix.sub_apply, discretePredecessor_mul_succ]
  rw [← he, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [h0,hA,Fin.val_zero,zero_add,pow_zero,one_mul]
    congr 1
    ext i j
    simpa [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero] using hs i j.succ
  · intro i _ hi
    have hs' : (i.pred hi).succ = i := Fin.succ_pred i hi
    rw [← hs', hs _, hA, hA, sub_self]
    simp
  · simp

/-- Dividing each row by a positive scalar preserves strict positivity. -/
theorem det_row_normalized_pos_iff {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (d : Fin k → ℝ) (hd : ∀ i, 0 < d i) :
    0 < (Matrix.of (fun i j => A i j / d i)).det ↔ 0 < A.det := by
  let D := Matrix.diagonal (fun i => (d i)⁻¹)
  have he : Matrix.of (fun i j => A i j / d i) = D*A := by
    ext i j
    simp [D, Matrix.diagonal_mul, div_eq_inv_mul]
  have hD : 0 < D.det := by
    dsimp [D]
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos (fun i _ => inv_pos.mpr (hd i))
  rw [he, Matrix.det_mul]
  exact mul_pos_iff_of_pos_left hD

#print axioms det_first_column_one_eq_det_adjacent_rows
#print axioms det_row_normalized_pos_iff

end Nuttall
