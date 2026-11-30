import Nuttall.ShiftSchurFirstColumn
import Nuttall.ShiftCoefficientFormula
import Nuttall.ShiftScalarCorrectionEnvelope
import Nuttall.ShiftSymmetricParity

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

/-- The `e₁` bound in §4.4 for the operator norm of the discarded
corrections, using the exact set of retained theta terms. -/
theorem norm_shiftSchurComparison_error_le_budget {M k K : ℕ} {u : ℝ}
    (hM : 2*(k-1) ≤ M) (hK : 1 ≤ K) (hu : 0 ≤ u)
    (hd : ∀ n ∈ Finset.Icc 2 K, 0 < thetaKnot n/u ∧ thetaKnot n/u < 1) :
    let A := (∑ n ∈ Finset.Icc 1 K, (Real.sqrt (n:ℝ))⁻¹ •
      correctedShiftCore M k u (thetaKnot n/u)) * shiftSignMatrix k
    ‖realMatrixSymmetricPart A-shiftSchurComparison M k K u‖ ≤
      ∑ n ∈ Finset.Icc 2 K, let d := thetaKnot n/u; let s := shiftScale d
        (Real.sqrt (n:ℝ))⁻¹ * (2*u/((M:ℝ)+1)*s^(M-2*(k-1))*
          Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)) := by
  apply (norm_shiftSchurComparison_error_le M k K u hK).trans
  apply Finset.sum_le_sum
  intro n hn
  let d := thetaKnot n/u
  let s := shiftScale d
  let C := shiftCore M k d
  let V := shiftCorrectionMatrix M k d
  let q := u/((M:ℝ)+1)
  have hq : 0 ≤ q := div_nonneg hu (by positivity)
  have he : correctedShiftCore M k u d-C = -(q • (V*C+C*V.transpose)) := by
    unfold correctedShiftCore
    change C-q • (V*C+C*V.transpose)-C = _
    abel
  change (Real.sqrt (n:ℝ))⁻¹*‖correctedShiftCore M k u d-C‖ ≤ _
  rw [he, norm_neg, norm_smul, Real.norm_of_nonneg hq]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  obtain ⟨hd₀, hd₁⟩ := hd n hn
  let v := Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)
  have hc : ‖V*C+C*V.transpose‖ ≤ 2*s^(M-2*(k-1))*v :=
    norm_shiftScalarCorrection_terms_le hM hd₀ hd₁
  exact (mul_le_mul_of_nonneg_left hc hq).trans_eq (by dsimp only [q, d, s, v]; ring)

private theorem shiftCore_isSymm (M k : ℕ) (d : ℝ) : (shiftCore M k d).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  simp only [Matrix.transpose_apply, shiftCore, Matrix.of_apply]
  rw [bilinearCoeff_symm M _ _ _ j.val i.val, mul_comm (M.choose j.val:ℝ)]

private theorem correctedShiftCore_isSymm (M k : ℕ) (u d : ℝ) :
    (correctedShiftCore M k u d).IsSymm := by
  let C := shiftCore M k d
  let V := shiftCorrectionMatrix M k d
  have hC : C.IsSymm := shiftCore_isSymm M k d
  have hV : (V*C+C*V.transpose).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hC.eq, add_comm]
  exact hC.sub (hV.smul (u/((M:ℝ)+1)))

/-- The comparison matrix in the Schur test has zero entries between
opposite parities, including after retaining the first correction. -/
theorem shiftSchurComparison_cross_parity_zero (M k K : ℕ) (u : ℝ) (i j : Fin k)
    (h : ¬(Even i.val ↔ Even j.val)) : shiftSchurComparison M k K u i j = 0 := by
  let Q (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹ • shiftCore M k (thetaKnot n/u)
  have htail : (∑ n ∈ Finset.Icc 2 K, Q n).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]
    apply Finset.sum_congr rfl
    intro n _
    exact ((shiftCore_isSymm M k (thetaKnot n/u)).smul ((Real.sqrt (n:ℝ))⁻¹)).eq
  unfold shiftSchurComparison
  rw [realMatrixSymmetricPart_mul_shiftSignMatrix _ ((correctedShiftCore_isSymm M k u 0).add htail),
    ite_eq_right h]

/-- Removing the central row and column leaves the comparison matrix at
the same degree, with a smaller leading square. -/
theorem shiftSchurComparison_leading_submatrix {M k q K : ℕ} (hq : q ≤ k) (hk : k ≤ M+1)
    (u : ℝ) :
    (shiftSchurComparison M k K u).submatrix (Fin.castLE hq) (Fin.castLE hq) =
      shiftSchurComparison M q K u := by
  ext i j
  simp only [Matrix.submatrix_apply, shiftSchurComparison, realMatrixSymmetricPart,
    shiftSignMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.mul_diagonal, Matrix.sum_apply, smul_eq_mul,
    correctedShiftCore_apply_chooseSums hk,
    correctedShiftCore_apply_chooseSums (hq.trans hk), shiftCore, Matrix.of_apply, Fin.val_castLE]

#print axioms norm_shiftSchurComparison_error_le_budget
#print axioms shiftSchurComparison_cross_parity_zero
#print axioms shiftSchurComparison_leading_submatrix

end Nuttall
