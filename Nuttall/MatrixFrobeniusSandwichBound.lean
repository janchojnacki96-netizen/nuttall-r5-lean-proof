import Nuttall.MatrixFrobeniusSandwichL2
import Nuttall.PhiBargmannCongruenceL2Bound

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- Bounding the two Euclidean congruence factors by two bounds
the squared Frobenius norm by sixteen times the original square. -/
theorem bargmann_matrixFrobeniusSq_sandwich_le {p : ℕ}
    (S G : Matrix (Fin p) (Fin p) ℝ)
    (hGram : S*S.transpose = Matrix.diagonal (fun i : Fin p => (i.val:ℝ)))
    {X : ℝ} (hX : 0 < X) (hp : (p:ℝ) ≤ X) :
    let P : Matrix (Fin p) (Fin p) ℝ := 1+(Real.sqrt X)⁻¹ • S
    matrixFrobeniusSq (P*G*P.transpose) ≤ 16*matrixFrobeniusSq G := by
  intro P
  have hn : ‖P‖ ≤ 2 := bargmann_congruence_l2Norm_le S hGram hX hp
  have hG : 0 ≤ matrixFrobeniusSq G := by unfold matrixFrobeniusSq; positivity
  calc
    _ ≤ ‖P‖^4*matrixFrobeniusSq G := matrixFrobeniusSq_sandwich_le P G
    _ ≤ (2:ℝ)^4*matrixFrobeniusSq G :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg P) hn 4) hG
    _ = _ := by norm_num

end Nuttall

namespace Nuttall

open scoped Matrix.Norms.Frobenius

theorem frobenius_norm_eq_sqrt_matrixFrobeniusSq {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℝ) :
    ‖G‖ = Real.sqrt (matrixFrobeniusSq G) := by
  rw [Matrix.frobenius_norm_def,Real.sqrt_eq_rpow,matrixFrobeniusSq,Finset.sum_comm]
  congr 1
  simp only [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast, Real.norm_eq_abs,sq_abs]

/-- Independently of dimension, the Frobenius congruence costs a factor of four. -/
theorem bargmann_frobenius_sandwich_le {p : ℕ}
    (S G : Matrix (Fin p) (Fin p) ℝ)
    (hGram : S*S.transpose = Matrix.diagonal (fun i : Fin p => (i.val:ℝ)))
    {X : ℝ} (hX : 0 < X) (hp : (p:ℝ) ≤ X) :
    let P : Matrix (Fin p) (Fin p) ℝ := 1+(Real.sqrt X)⁻¹ • S
    ‖P*G*P.transpose‖ ≤ 4*‖G‖ := by
  intro P
  rw [frobenius_norm_eq_sqrt_matrixFrobeniusSq,frobenius_norm_eq_sqrt_matrixFrobeniusSq]
  have H := Real.sqrt_le_sqrt (bargmann_matrixFrobeniusSq_sandwich_le S G hGram hX hp)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16), show Real.sqrt (16:ℝ) = 4 by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 16)
    nlinarith only [h, Real.sqrt_nonneg (16:ℝ)]] at H
  exact H

#print axioms bargmann_frobenius_sandwich_le

end Nuttall
