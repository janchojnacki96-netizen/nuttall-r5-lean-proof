import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open Matrix WithLp

/-- Write the squared Frobenius norm explicitly to avoid ambiguity
between this norm and the Euclidean operator norm. -/
noncomputable def matrixFrobeniusSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  ∑ j : n, ∑ i : m, (A i j)^2

theorem matrixFrobeniusSq_mul_left {m n l : Type*}
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    matrixFrobeniusSq (A*B) ≤ ‖A‖^2 * matrixFrobeniusSq B := by
  unfold matrixFrobeniusSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x : EuclideanSpace ℝ n := toLp 2 (fun i => B i j)
  let y : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)
  have he (i : m) : y i = (A*B) i j := by
    change (A *ᵥ (fun i => B i j)) i = (A*B) i j
    simp [Matrix.mulVec,Matrix.mul_apply,dotProduct]
  have hx (i : n) : x i = B i j := rfl
  have H : ‖y‖ ≤ ‖A‖*‖x‖ := Matrix.l2_opNorm_mulVec A x
  have H' := (sq_le_sq₀ (norm_nonneg y) (by positivity)).mpr H
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq y, EuclideanSpace.real_norm_sq_eq x] at H'
  simpa only [he,hx] using H'

theorem matrixFrobeniusSq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : matrixFrobeniusSq A.transpose = matrixFrobeniusSq A := by
  simp only [matrixFrobeniusSq,Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Right multiplication by the transpose of P costs the same
Euclidean operator norm as left multiplication by P. -/
theorem matrixFrobeniusSq_mul_transpose_right {m n l : Type*}
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq n]
    (A : Matrix m n ℝ) (P : Matrix l n ℝ) :
    matrixFrobeniusSq (A*P.transpose) ≤ ‖P‖^2*matrixFrobeniusSq A := by
  have H := matrixFrobeniusSq_mul_left P A.transpose
  have HE : (A*P.transpose).transpose = P*A.transpose := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [← matrixFrobeniusSq_transpose (A*P.transpose),HE]
  simpa only [matrixFrobeniusSq_transpose] using H

theorem matrixFrobeniusSq_sandwich_le {p : ℕ} (P G : Matrix (Fin p) (Fin p) ℝ) :
    matrixFrobeniusSq (P*G*P.transpose) ≤ ‖P‖^4*matrixFrobeniusSq G := by
  calc
    _ ≤ ‖P‖^2*matrixFrobeniusSq (P*G) := matrixFrobeniusSq_mul_transpose_right (P*G) P
    _ ≤ ‖P‖^2*(‖P‖^2*matrixFrobeniusSq G) :=
      mul_le_mul_of_nonneg_left (matrixFrobeniusSq_mul_left P G) (sq_nonneg _)
    _ = _ := by ring

#print axioms matrixFrobeniusSq_sandwich_le

end Nuttall
