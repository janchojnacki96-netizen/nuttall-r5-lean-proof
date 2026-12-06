import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Real.Basic

/-! Orientation of the stationary row in mixed confluence. -/
namespace Nuttall.LimitTwo

open Matrix

/-- Moving a fixed first row to position p changes the determinant by (-1)^p.
The remaining rows and their order are unchanged. -/
theorem det_insertNth_row {R : Type*} [CommRing R] {n : ℕ} (p : Fin (n+1))
    (v : Fin (n+1) → R) (W : Matrix (Fin n) (Fin (n+1)) R) :
    Matrix.det (Matrix.of (p.insertNth v W)) =
      (-1 : R)^p.val * Matrix.det (Matrix.of ((0 : Fin (n+1)).insertNth v W)) := by
  let M (q : Fin (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of (q.insertNth v W)
  have hr (q : Fin (n+1)) : M q q = v := by
    change Fin.insertNth (α := fun _ => Fin (n+1) → R) q v (fun j => W j) q = v
    exact Fin.insertNth_apply_same (α := fun _ => Fin (n+1) → R) q v (fun j => W j)
  have hm (q j : Fin (n+1)) :
      (M q).submatrix q.succAbove j.succAbove = W.submatrix id j.succAbove := by
    ext r c
    change (Fin.insertNth (α := fun _ => Fin (n+1) → R) q v (fun j => W j) (q.succAbove r)) (j.succAbove c) = _
    exact congrFun (Fin.insertNth_apply_succAbove
      (α := fun _ => Fin (n+1) → R) q v (fun i => W i) r) (j.succAbove c)
  change (M p).det = (-1 : R)^p.val * (M 0).det
  rw [Matrix.det_succ_row (M p) p, Matrix.det_succ_row (M 0) 0, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hr, hm, Fin.val_zero, zero_add, pow_add, mul_assoc]

/-- The version for a matrix whose stationary row is already first. -/
theorem det_moveFirstRow {R : Type*} [CommRing R] {n : ℕ}
    (p : Fin (n+1)) (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    Matrix.det (Matrix.of (Fin.insertNth (α := fun _ => Fin (n+1) → R)
      p (A 0) (fun i => A i.succ))) = (-1 : R)^p.val * A.det := by
  let W : Matrix (Fin n) (Fin (n+1)) R := Matrix.of fun i j => A i.succ j
  have he : Matrix.of (Fin.insertNth (α := fun _ => Fin (n+1) → R)
      (0 : Fin (n+1)) (A 0) (fun i => A i.succ)) = A := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · exact congrFun (Fin.insertNth_apply_same (α := fun _ => Fin (n+1) → R)
        0 (A 0) (fun k => A k.succ)) j
    · have hh := congrFun (Fin.insertNth_apply_succAbove
        (α := fun _ => Fin (n+1) → R) 0 (A 0) (fun k => A k.succ) k) j
      simpa only [Fin.succAbove_zero, Matrix.of_apply] using hh
  calc
    _ = (-1 : R)^p.val * Matrix.det (Matrix.of (Fin.insertNth
          (α := fun _ => Fin (n+1) → R) (0 : Fin (n+1)) (A 0) (fun i => A i.succ))) :=
      det_insertNth_row p (A 0) W
    _ = _ := by rw [he]

/-- The factor on the sign is the same factor as on the determinant. -/
theorem signed_det_moveFirstRow {n : ℕ} (p : Fin (n+1))
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (s : ℝ)
    (hs : 0 ≤ s * A.det) :
    0 ≤ ((-1 : ℝ)^p.val * s) * Matrix.det (Matrix.of
      (Fin.insertNth (α := fun _ => Fin (n+1) → ℝ) p (A 0) (fun i => A i.succ))) := by
  rw [det_moveFirstRow]
  have h : (-1 : ℝ)^p.val * (-1 : ℝ)^p.val = 1 := by rw [← mul_pow]; simp
  calc
    0 ≤ s * A.det := hs
    _ = _ := by
      conv_lhs => rw [← one_mul (s * A.det), ← h]
      ac_rfl

#print axioms det_insertNth_row
#print axioms det_moveFirstRow
#print axioms signed_det_moveFirstRow

end Nuttall.LimitTwo
