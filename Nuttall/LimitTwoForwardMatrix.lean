import Nuttall.LimitTwoForwardConfluence
import Mathlib.LinearAlgebra.Matrix.Block

/-! The row operation that changes consecutive evaluations into normalized
forward differences, with positive determinant for positive spacing. -/

namespace Nuttall.LimitTwo

open scoped fwdDiff

noncomputable def forwardRowMatrix (n : ℕ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val ≤ i.val then
    (((-1 : ℤ) ^ (i.val - j.val) * i.val.choose j.val : ℤ) : ℝ) / h ^ i.val else 0

theorem forwardRowMatrix_det_pos (n : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < (forwardRowMatrix n h).det := by
  have ht : (forwardRowMatrix n h).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right (not_le_of_gt hij)
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply Finset.prod_pos
  intro i _
  simp [forwardRowMatrix, hh]

theorem forwardRowMatrix_mulVec (n : ℕ) (h a : ℝ) (f : ℝ → ℝ) (i : Fin n) :
    (forwardRowMatrix n h).mulVec (fun j => f (a + j.val • h)) i =
      ((Δ_[h])^[i.val] f) a / h ^ i.val := by
  classical
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [Matrix.mulVec, dotProduct, forwardRowMatrix, zsmul_eq_mul]
  let g : ℕ → ℝ := fun j =>
    if j ≤ i.val then
      ((((-1 : ℤ) ^ (i.val-j) * i.val.choose j : ℤ) : ℝ) / h^i.val) * f (a+j • h)
    else 0
  have he : (∑ j : Fin n,
      (if j.val ≤ i.val then (((-1 : ℤ)^(i.val-j.val) * i.val.choose j.val : ℤ) : ℝ) /
        h^i.val else 0) * f (a+j.val • h)) = ∑ j : Fin n, g j.val := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ i.val <;> simp [g, hj]
  rw [he, Fin.sum_univ_eq_sum_range g]
  calc
    (∑ j ∈ Finset.range n, g j) = ∑ j ∈ Finset.range (i.val+1), g j := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt i.isLt))
      intro j _ hj
      have hji : ¬ j ≤ i.val := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
      simp [g, hji]
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hhj : j ≤ i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [g, ite_eq_left hhj, div_eq_mul_inv]
      ac_rfl

/-- The two positive triangular operations on an additive sample
matrix give the mixed forward differences, without changing node order. -/
theorem rectangular_forwardRowMatrix (n m : ℕ) (h a : ℝ) (f : ℝ → ℝ) (i : Fin n) (j : Fin m) :
    let T := forwardRowMatrix n h
    let S := forwardRowMatrix m h
    let M : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun k l => f (a + k.val • h + l.val • h)
    (T * M * S.transpose) i j = ((Δ_[h])^[i.val+j.val] f) a / h^(i.val+j.val) := by
  dsimp only
  let T := forwardRowMatrix n h
  let S := forwardRowMatrix m h
  let M : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun k l => f (a + k.val • h + l.val • h)
  change (T * M * S.transpose) i j = _
  have hx (k : Fin n) : (M * S.transpose) k j =
      ((Δ_[h])^[j.val] f) (a+k.val • h) / h^j.val := by
    rw [← forwardRowMatrix_mulVec m h (a + k.val • h) f j, Matrix.mul_apply]
    simp only [ Matrix.transpose_apply, Matrix.mulVec, dotProduct, M, S, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro l _
    ac_rfl
  rw [Matrix.mul_assoc]
  let g : ℝ → ℝ := fun x => ((Δ_[h])^[j.val] f) x / h^j.val
  have he : (T * (M * S.transpose)) i j = T.mulVec (fun k => g (a+k.val • h)) i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, hx, g]
  rw [he, forwardRowMatrix_mulVec]
  have hg : g = (h^j.val)⁻¹ • ((Δ_[h])^[j.val] f) := by
    funext x
    exact div_eq_inv_mul _ _
  rw [hg, fwdDiff_iter_const_smul, ← Function.iterate_add_apply, pow_add]
  simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, div_div, mul_comm]

/-- Equal-size specialization of the two triangular operations. -/
theorem double_forwardRowMatrix (n : ℕ) (h a : ℝ) (f : ℝ → ℝ) (i j : Fin n) :
    let T := forwardRowMatrix n h
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => f (a + k.val • h + l.val • h)
    (T * M * T.transpose) i j = ((Δ_[h])^[i.val+j.val] f) a / h^(i.val+j.val) :=
  rectangular_forwardRowMatrix n n h a f i j

#print axioms forwardRowMatrix_det_pos
#print axioms forwardRowMatrix_mulVec
#print axioms rectangular_forwardRowMatrix
#print axioms double_forwardRowMatrix

end Nuttall.LimitTwo
