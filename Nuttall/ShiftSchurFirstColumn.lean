import Nuttall.ShiftCorrectionNorm
import Nuttall.RealMatrixSymmetricMargin
import Nuttall.ShiftLegendreCentral
import Nuttall.ThetaKnot

namespace Nuttall

open Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

/-- The squared norm of the strictly lower part of the last row of the
first parity correction is bounded by the Gaussian sum from §4.4. -/
theorem sum_shiftTriangular_last_sameParity_sq_le (l : ℕ) :
    (∑ j : Fin l, if j.val%2 = l%2 then
      (shiftTriangular (2*l) (l+1) (Fin.last l) j.castSucc)^2 else 0) ≤
      Real.sqrt (Real.pi*((2:ℝ)*l+1)/32) := by
  let S := Finset.univ.filter (fun j : Fin l => j.val%2=l%2)
  let f (j : Fin l) := (l-j.val)/2-1
  let N := (2:ℝ)*l+1
  have hN : 0 < N := by dsimp [N]; positivity
  have hdist (j : Fin l) (hj : j ∈ S) : l-j.val = 2*(f j+1) := by
    have hmod := (Finset.mem_filter.mp hj).2
    have hlt := j.isLt
    dsimp [f]
    omega
  have hinj : Set.InjOn f S := by
    intro j hj k hk h
    have h₁ := hdist j hj
    have h₂ := hdist k hk
    have hj' := j.isLt
    have hk' := k.isLt
    apply Fin.ext
    omega
  calc
    _ = ∑ j ∈ S, (shiftTriangular (2*l) (l+1) (Fin.last l) j.castSucc)^2 := by
      simp only [S, Finset.sum_filter]
    _ ≤ ∑ m ∈ Finset.range l, Real.exp (-((m:ℝ)+1)^2/(N/8)) := by
      apply Finset.sum_le_sum_of_injOn f hinj
      · intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have h := hdist j hj
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        have hdist' : (l:ℝ)-j.val = 2*((f j:ℝ)+1) := by
          rw [← Nat.cast_sub j.isLt.le, hdist j hj]
          push_cast
          ring
        have h₀ : 0 ≤ shiftTriangular (2*l) (l+1) (Fin.last l) j.castSucc := by
          simp only [shiftTriangular, Matrix.of_apply]
          split_ifs <;> positivity
        have h₁ := shiftTriangular_entry_le_gaussian (M := 2*l) (k := l+1)
          (by omega) (Fin.last l) j.castSucc
        have h₂ : shiftTriangular (2*l) (l+1) (Fin.last l) j.castSucc ≤
            Real.exp (-(2*((f j:ℝ)+1))^2/N) := by
          simpa only [Fin.val_last, Fin.val_castSucc, hdist', Nat.cast_mul, Nat.cast_ofNat, N] using h₁
        refine (pow_le_pow_left₀ h₀ h₂ 2).trans_eq ?_
        rw [pow_two, ← Real.exp_add]
        congr 1
        field_simp [hN.ne']
        ring
      · intro _ _ _
        exact Real.exp_nonneg _
    _ ≤ Real.sqrt (Real.pi*(N/8))/2 := sum_shift_gaussian_le l (by positivity)
    _ = _ := by
      change Real.sqrt (Real.pi*(N/8))/2 = Real.sqrt (Real.pi*N/32)
      rw [show Real.pi*N/32 = (Real.pi*(N/8))/4 by ring,
        Real.sqrt_div (by positivity : 0 ≤ Real.pi*(N/8)),
        show Real.sqrt 4 = 2 by
          rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]]

private theorem firstCorrectedShift_last_off_diag (l : ℕ) (u : ℝ) (j : Fin l) :
    realMatrixSymmetricPart (correctedShiftCore (2*l) (l+1) u 0 * shiftSignMatrix (l+1))
      (Fin.last l) j.castSucc =
      if j.val%2 = l%2 then
        -(u/((2:ℝ)*l+1))*shiftTriangular (2*l) (l+1) (Fin.last l) j.castSucc else 0 := by
  have hlt : j.castSucc < Fin.last l := j.isLt
  have hlo := shiftCorrectionMatrix_off_diag (M := 2*l) 0 hlt.ne'
  have hhi : shiftCorrectionMatrix (2*l) (l+1) 0 j.castSucc (Fin.last l) = 0 := by
    rw [shiftCorrectionMatrix_off_diag 0 hlt.ne]
    simp [shiftTriangular, not_le_of_gt hlt]
  have hpar : j.val%2 = l%2 ↔ (j.val%2=0 ↔ l%2=0) := by omega
  rw [correctedShiftCore, shiftCore_zero (2*l) (l+1) (by omega)]
  simp only [realMatrixSymmetricPart, shiftSignMatrix, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply_ne _ hlt.ne, Matrix.diagonal_apply_ne _ hlt.ne', smul_eq_mul,
    hlo, hhi, Fin.val_last, Fin.val_castSucc, neg_one_pow_eq_ite, Nat.even_iff,
    Nat.cast_mul, Nat.cast_ofNat]
  simp only [hpar]
  by_cases h₁ : j.val%2=0 <;> by_cases h₂ : l%2=0 <;> simp [h₁,h₂] <;> ring

/-- The first theta summand supplies the exact central diagonal `1-u/N`. -/
theorem firstCorrectedShift_last_diag (l : ℕ) (u : ℝ) :
    realMatrixSymmetricPart (correctedShiftCore (2*l) (l+1) u 0 * shiftSignMatrix (l+1))
      (Fin.last l) (Fin.last l) = 1-u/((2:ℝ)*l+1) := by
  have hv : shiftCorrectionMatrix (2*l) (l+1) 0 (Fin.last l) (Fin.last l) = 1/2 := by
    rw [shiftCorrectionMatrix_diag (by omega)]
    norm_num
  rw [correctedShiftCore, shiftCore_zero (2*l) (l+1) (by omega)]
  simp only [realMatrixSymmetricPart, shiftSignMatrix, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq, smul_eq_mul, hv, Fin.val_last, Nat.cast_mul, Nat.cast_ofNat,
    neg_one_pow_eq_ite]
  split_ifs <;> ring

/-- The off-diagonal coupling contributed by the first theta summand has
squared norm at most `g₀²` in the central Schur test. -/
theorem sum_firstCorrectedShift_last_off_sq_le (l : ℕ) (u : ℝ) :
    (∑ j : Fin l,
      (realMatrixSymmetricPart (correctedShiftCore (2*l) (l+1) u 0 * shiftSignMatrix (l+1))
        (Fin.last l) j.castSucc)^2) ≤
      (u/((2:ℝ)*l+1))^2 * Real.sqrt (Real.pi*((2:ℝ)*l+1)/32) := by
  have he (j : Fin l) :
      (realMatrixSymmetricPart (correctedShiftCore (2*l) (l+1) u 0 * shiftSignMatrix (l+1))
        (Fin.last l) j.castSucc)^2 =
      (u/((2:ℝ)*l+1))^2 * (if j.val%2=l%2 then
        (shiftTriangular (2*l) (l+1) (Fin.last l) j.castSucc)^2 else 0) := by
    rw [firstCorrectedShift_last_off_diag]
    split_ifs <;> simp [mul_pow]
  rw [Finset.sum_congr rfl (fun j _ => he j), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_shiftTriangular_last_sameParity_sq_le l) (sq_nonneg _)

/-- The Schur comparison keeps the first theta term with its correction
and uses uncorrected matrices for the other terms. -/
noncomputable def shiftSchurComparison (M k K : ℕ) (u : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  realMatrixSymmetricPart ((correctedShiftCore M k u 0 + ∑ n ∈ Finset.Icc 2 K,
    (Real.sqrt (n:ℝ))⁻¹ • shiftCore M k (thetaKnot n/u)) * shiftSignMatrix k)

/-- The remaining uncorrected diagonal is the signed Legendre sum. -/
theorem firstCorrected_add_uncorrected_central_diag (l K : ℕ) (u : ℝ) :
    shiftSchurComparison (2*l) (l+1) K u (Fin.last l) (Fin.last l) =
      1-u/((2:ℝ)*l+1) + ∑ n ∈ Finset.Icc 2 K,
        (Real.sqrt (n:ℝ))⁻¹ * aeval ((thetaKnot n/u)^2) (shiftedLegendre l) := by
  unfold shiftSchurComparison
  rw [Matrix.add_mul, realMatrixSymmetricPart_add, Matrix.add_apply, firstCorrectedShift_last_diag]
  congr 1
  have hdiag (A : Matrix (Fin (l+1)) (Fin (l+1)) ℝ) :
      realMatrixSymmetricPart A (Fin.last l) (Fin.last l) = A (Fin.last l) (Fin.last l) := by
    simp only [realMatrixSymmetricPart, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [hdiag]
  simp only [shiftSignMatrix, Matrix.mul_diagonal, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_assoc]
  congr 1
  simpa only [shiftSignMatrix, Matrix.mul_diagonal] using
    shiftCore_last_diag_eq_shiftedLegendre l (thetaKnot n/u)

/-- The error in the comparison comes only from the remaining theta corrections. -/
theorem norm_shiftSchurComparison_error_le (M k K : ℕ) (u : ℝ) (hK : 1 ≤ K) :
    let A := (∑ n ∈ Finset.Icc 1 K, (Real.sqrt (n:ℝ))⁻¹ •
      correctedShiftCore M k u (thetaKnot n/u)) * shiftSignMatrix k
    ‖realMatrixSymmetricPart A-shiftSchurComparison M k K u‖ ≤
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ *
        ‖correctedShiftCore M k u (thetaKnot n/u)-shiftCore M k (thetaKnot n/u)‖ := by
  let X (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹ • correctedShiftCore M k u (thetaKnot n/u)
  let Y (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹ • shiftCore M k (thetaKnot n/u)
  have hK' : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl,hK⟩
  have herase : (Finset.Icc 1 K).erase 1 = Finset.Icc 2 K := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hsum : (∑ n ∈ Finset.Icc 1 K, X n) =
      correctedShiftCore M k u 0 + ∑ n ∈ Finset.Icc 2 K, X n := by
    rw [← Finset.add_sum_erase _ X hK', herase]
    simp [X, thetaKnot]
  have hJ : ‖shiftSignMatrix k‖ ≤ 1 := by
    rw [shiftSignMatrix, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; simp)
  change ‖realMatrixSymmetricPart ((∑ n ∈ Finset.Icc 1 K, X n)*shiftSignMatrix k)-
    shiftSchurComparison M k K u‖ ≤ _
  unfold shiftSchurComparison
  change ‖realMatrixSymmetricPart ((∑ n ∈ Finset.Icc 1 K, X n)*shiftSignMatrix k)-
    realMatrixSymmetricPart ((correctedShiftCore M k u 0 + ∑ n ∈ Finset.Icc 2 K, Y n)*
      shiftSignMatrix k)‖ ≤ _
  rw [← realMatrixSymmetricPart_sub, ← sub_mul, hsum, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine (norm_realMatrixSymmetricPart_le _).trans ((Matrix.l2_opNorm_mul _ _).trans ?_)
  refine (mul_le_of_le_one_right (norm_nonneg _) hJ).trans ((norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro n hn
  dsimp only [X, Y]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

#print axioms sum_firstCorrectedShift_last_off_sq_le
#print axioms firstCorrected_add_uncorrected_central_diag
#print axioms norm_shiftSchurComparison_error_le

end Nuttall
