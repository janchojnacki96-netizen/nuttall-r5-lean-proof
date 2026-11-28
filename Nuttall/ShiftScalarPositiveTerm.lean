import Nuttall.ShiftScalarOuterParity
import Nuttall.ShiftScalarCorrectionEnvelope
import Nuttall.ShiftCorrectionNorm

namespace Nuttall

open scoped Matrix.Norms.L2Operator

theorem norm_shiftScalarSignMatrix_le_one (k : ℕ) : ‖shiftSignMatrix k‖ ≤ 1 := by
  rw [shiftSignMatrix, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; simp)

private theorem norm_scalarSym_of_signed_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ‖realMatrixSymmetricPart (A*shiftSignMatrix k)‖ ≤ ‖A‖ :=
  (norm_realMatrixSymmetricPart_le _).trans ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_shiftScalarSignMatrix_le_one k)))

/-- The full contraction bound on an active positive shift after correction. -/
theorem norm_scalarCorrected_coarse_le {M k : ℕ} (hM : 2*(k-1) ≤ M)
    {u d : ℝ} (hu : 0 ≤ u) (hd₀ : 0 ≤ d) (hd₁ : d < 1) :
    let N := (M:ℝ)+1
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (1+u*(1/N+Real.sqrt (Real.pi/N)))*shiftScale d^(M-2*(k-1)) := by
  let N := (M:ℝ)+1
  let V := shiftCorrectionMatrix M k d
  let C := shiftCore M k d
  let q := u/N
  have hN : 0 < N := by dsimp [N]; positivity
  have hq : 0 ≤ q := div_nonneg hu hN.le
  have ht : ‖V.transpose‖ = ‖V‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hR : Real.sqrt (Real.pi*N)/N = Real.sqrt (Real.pi/N) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.2 hN).ne', hN.ne']
    nlinarith only [Real.sq_sqrt hN.le]
  have hV := norm_shiftCorrectionMatrix_le hM hd₀ hd₁.le
  have hC : ‖C‖ ≤ shiftScale d^(M-2*(k-1)) := norm_shiftCore_le_pow hd₀ hd₁ hM
  apply (norm_scalarSym_of_signed_le _).trans
  change ‖C-q • (V*C+C*V.transpose)‖ ≤ (1+u*(1/N+Real.sqrt (Real.pi/N)))*_
  calc
    _ ≤ ‖C‖+‖q • (V*C+C*V.transpose)‖ := norm_sub_le _ _
    _ ≤ ‖C‖+q*(‖V‖*‖C‖+‖C‖*‖V.transpose‖) := by
      rw [norm_smul, Real.norm_of_nonneg hq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))) hq)
    _ = (1+q*(2*‖V‖))*‖C‖ := by rw [ht]; ring
    _ ≤ (1+q*(1+Real.sqrt (Real.pi*N)))*shiftScale d^(M-2*(k-1)) := by
      apply mul_le_mul _ hC (norm_nonneg _) (by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hV]) hq)
    _ = _ := by
      congr 1
      dsimp [q]
      rw [← hR]
      ring

/-- Add the weighted correction to a symmetric norm bound for the
uncorrected signed term. -/
theorem norm_scalarCorrected_of_base_le {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {u d A : ℝ} (hu : 0 ≤ u) (hd : 0 < d) (hd₁ : d < 1)
    (hbase : ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ A) :
    let N := (M:ℝ)+1
    let s := shiftScale d
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      A+(2*u/N)*s^(M-2*(k-1))*
        Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) := by
  let N := (M:ℝ)+1
  let V := shiftCorrectionMatrix M k d
  let C := shiftCore M k d
  let J := shiftSignMatrix k
  let q := u/N
  let s := shiftScale d
  let vw := Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)
  have hq : 0 ≤ q := by dsimp [q,N]; positivity
  change ‖realMatrixSymmetricPart ((C-q • (V*C+C*V.transpose))*J)‖ ≤
    A+(2*u/N)*s^(M-2*(k-1))*vw
  rw [sub_mul, Matrix.smul_mul, realMatrixSymmetricPart_sub, realMatrixSymmetricPart_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg hq]
  calc
    _ ≤ (A)+q*(2*s^(M-2*(k-1))*vw) := by
      exact add_le_add hbase
        (mul_le_mul_of_nonneg_left ((norm_scalarSym_of_signed_le _).trans
          (norm_shiftScalarCorrection_terms_le hk hd hd₁)) hq)
    _ = _ := by dsimp [q]; ring

/-- The sharper norm estimate for the corrected signed term when a bound
on the central entries of the reflection power is available. -/
theorem norm_scalarCorrected_fine_le {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {u d t A : ℝ} (hu : 0 ≤ u) (hd : 0 < d) (hd₁ : d < 1) (hA : 0 ≤ A)
    (he : ∀ i j : Fin k, (M:ℝ)/2-i.val ≤ t → (M:ℝ)/2-j.val ≤ t →
      |shiftReflectionPower M k d i j| ≤ A) :
    let N := (M:ℝ)+1
    let s := shiftScale d
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      A/(1-s^4)+2*s^t+(2*u/N)*s^(M-2*(k-1))*
        Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) :=
  norm_scalarCorrected_of_base_le hk hu hd hd₁
    (norm_realMatrixSymmetricPart_shiftCore_le hd hd₁ hk hA he)

/-- The uncorrected signed term is a contraction. -/
theorem norm_scalarBase_le_one {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d < 1) :
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ 1 := by
  apply (norm_scalarSym_of_signed_le _).trans ((norm_shiftCore_le_pow hd hd₁ hk).trans ?_)
  have hs : shiftScale d ≤ 1 := by
    unfold shiftScale
    apply (Real.sqrt_le_iff).2 ⟨zero_le_one, ?_⟩
    rw [one_pow]
    exact (div_le_one (by linarith)).2 (by linarith)
  exact pow_le_one₀ (shiftScale_pos hd hd₁).le hs

#print axioms norm_scalarCorrected_of_base_le
#print axioms norm_scalarCorrected_coarse_le
#print axioms norm_scalarCorrected_fine_le

end Nuttall
