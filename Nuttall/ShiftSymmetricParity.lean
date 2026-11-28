import Nuttall.RealMatrixSymmetricMargin
import Nuttall.ShiftCentralEntry

namespace Nuttall

open scoped Matrix Matrix.Norms.L2Operator

/-- A symmetric coefficient matrix splits into parity classes after multiplying
by the sign matrix and taking the symmetric part. -/
theorem realMatrixSymmetricPart_mul_shiftSignMatrix {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsSymm) (i j : Fin k) :
    realMatrixSymmetricPart (A * shiftSignMatrix k) i j =
      if (Even i.val ↔ Even j.val) then A i j * (-1:ℝ)^j.val else 0 := by
  have hs : A j i = A i j := congrFun (congrFun hA.eq i) j
  simp only [realMatrixSymmetricPart, shiftSignMatrix, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_diagonal, smul_eq_mul, hs,
    neg_one_pow_eq_ite]
  by_cases hi : Even i.val <;> by_cases hj : Even j.val <;> simp [hi,hj] <;> ring

/-- The parity identity applies to the normalized shifted coefficients
in the scalar norm table. -/
theorem realMatrixSymmetricPart_shiftCore_parity (M k : ℕ) (d : ℝ) (i j : Fin k) :
    realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k) i j =
      if (Even i.val ↔ Even j.val) then shiftCore M k d i j * (-1:ℝ)^j.val else 0 := by
  apply realMatrixSymmetricPart_mul_shiftSignMatrix
  ext a b
  simp only [Matrix.transpose_apply, shiftCore, Matrix.of_apply]
  rw [bilinearCoeff_symm M _ _ _ b.val a.val, mul_comm]

/-- The zero extension of one matrix block determined by a Boolean label. -/
def keepMatrixColor {ι : Type*} (color : ι → Bool) (b : Bool)
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if color i = b ∧ color j = b then A i j else 0

/-- A matrix with zero cross-block entries is bounded by a common
operator-norm upper bound for its two blocks. -/
theorem norm_le_of_matrixColor_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (color : ι → Bool) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ i j, color i ≠ color j → A i j = 0)
    (hbound : ∀ b : Bool, ‖keepMatrixColor color b A‖ ≤ C) :
    ‖A‖ ≤ C := by
  let L (B : Matrix ι ι ℝ) := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B
  let cut (b : Bool) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun i => if color i = b then v i else 0)
  have hsplit (v : EuclideanSpace ℝ ι) :
      ‖v‖^2 = ‖cut false v‖^2 + ‖cut true v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (v i)^2 =
      (if color i = false then v i else 0)^2 + (if color i = true then v i else 0)^2
    cases h : color i <;> simp [h]
  have hcomm (b : Bool) (v : EuclideanSpace ℝ ι) :
      cut b (L A v) = L (keepMatrixColor color b A) (cut b v) := by
    apply WithLp.ofLp_injective
    funext i
    change (if color i = b then (A *ᵥ v.ofLp) i else 0) =
      (keepMatrixColor color b A *ᵥ (cut b v).ofLp) i
    simp only [Matrix.mulVec, dotProduct, keepMatrixColor, Matrix.of_apply, cut, WithLp.ofLp_toLp]
    by_cases hi : color i = b
    · rw [ite_eq_left hi]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : color j = b
      · simp [hi,hj]
      · have h := hzero i j (by simpa only [hi, ne_comm] using hj)
        simp [hi,hj,h]
    · simp [hi]
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (L A).opNorm_le_bound hC fun v => ?_
  have hblock (b : Bool) : ‖cut b (L A v)‖ ≤ C*‖cut b v‖ := by
    rw [hcomm]
    have hb : ‖L (keepMatrixColor color b A)‖ ≤ C :=
      (Matrix.l2_opNorm_toEuclideanCLM _).trans_le (hbound b)
    exact ((L (keepMatrixColor color b A)).le_opNorm (cut b v)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hsplit (L A v)]
  calc
    _ ≤ (C*‖cut false v‖)^2 + (C*‖cut true v‖)^2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hblock false) _)
        (pow_le_pow_left₀ (norm_nonneg _) (hblock true) _)
    _ = (C*‖v‖)^2 := by simp only [mul_pow, hsplit v]; ring

/-- The parity estimate is used after multiplying the shifted matrix on
the right by the alternating sign diagonal. -/
theorem signed_det_pos_of_shiftSymmetric_margin {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : ‖realMatrixSymmetricPart (A * shiftSignMatrix k) - 1‖ < 1) :
    0 < (-1:ℝ)^(k*(k-1)/2)*A.det := by
  have h := det_pos_of_realMatrixSymmetricPart_margin _ hA
  have hJ : (shiftSignMatrix k).det = (-1:ℝ)^(k*(k-1)/2) := by
    rw [shiftSignMatrix, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id]
  rwa [Matrix.det_mul, hJ, mul_comm] at h

#print axioms realMatrixSymmetricPart_shiftCore_parity
#print axioms signed_det_pos_of_shiftSymmetric_margin
#print axioms norm_le_of_matrixColor_bounds

end Nuttall
