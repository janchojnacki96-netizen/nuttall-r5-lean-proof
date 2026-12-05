import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Nuttall

open scoped BigOperators

theorem det_remove_toeplitz_entry_signs {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (Matrix.of (fun (i j : Fin p) => (-1 : ℝ)^(i.val+j.val) * A i j)).det = A.det := by
  let v : Fin p → ℝ := fun i => (-1)^i.val
  have hmat :
      Matrix.of (fun (i j : Fin p) => (-1 : ℝ)^(i.val+j.val) * A i j) =
      Matrix.of (fun (i j : Fin p) =>
        v j * (Matrix.of (fun (k l : Fin p) => v k * A k l)) i j) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, v, pow_add]
    ring
  rw [hmat, Matrix.det_mul_row, Matrix.det_mul_column]
  have hv : (∏ i, v i) * (∏ i, v i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    dsimp [v]
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, hv, one_mul]

#print axioms det_remove_toeplitz_entry_signs

end Nuttall
