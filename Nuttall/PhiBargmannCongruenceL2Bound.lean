import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped Matrix Matrix.Norms.L2Operator
open Matrix

/-- The subdiagonal raising matrix has Euclidean operator norm at
most √p, by its known diagonal Gram matrix. -/
theorem bargmann_shift_l2Norm_le {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hGram : S*S.transpose = Matrix.diagonal (fun i : Fin p => (i.val:ℝ))) :
    ‖S‖ ≤ Real.sqrt (p:ℝ) := by
  have H := Matrix.l2_opNorm_conjTranspose_mul_self S.transpose
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose,hGram,
    Matrix.l2_opNorm_diagonal] at H
  have Ht : ‖S.transpose‖ = ‖S‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose S
  rw [Ht,← pow_two] at H
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg _),← H]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast i.isLt.le

/-- The congruence factor in the normalized theta matrix has
Euclidean operator norm at most two at rank p when X ≥ p. -/
theorem bargmann_congruence_l2Norm_le {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hGram : S*S.transpose = Matrix.diagonal (fun i : Fin p => (i.val:ℝ)))
    {X : ℝ} (hX : 0 < X) (hp : (p:ℝ) ≤ X) :
    ‖(1 : Matrix (Fin p) (Fin p) ℝ)+(Real.sqrt X)⁻¹ • S‖ ≤ 2 := by
  have hc : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have H := (bargmann_shift_l2Norm_le S hGram).trans (Real.sqrt_le_sqrt hp)
  have hOne : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    simp
  calc
    _ ≤ ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ + ‖(Real.sqrt X)⁻¹ • S‖ :=
      norm_add_le _ _
    _ ≤ 1 + (Real.sqrt X)⁻¹*Real.sqrt X := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le)]
      exact add_le_add hOne (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hc.le))
    _ = _ := by rw [inv_mul_cancel₀ hc.ne']; norm_num

#print axioms bargmann_congruence_l2Norm_le

end Nuttall
