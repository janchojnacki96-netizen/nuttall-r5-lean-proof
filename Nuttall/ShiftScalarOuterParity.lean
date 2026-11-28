import Nuttall.ShiftParityEnvelope

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- The signed coefficient matrix on one full parity class. -/
noncomputable def shiftScalarParity (M k p : ℕ) (d : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if i.val%2 = p ∧ j.val%2 = p
    then shiftCore M k d i j * (-1:ℝ)^j.val else 0

/-- Removing the central square costs at most two outer diagonal
scalings of norm s^t. No estimate on individual outer entries is needed. -/
theorem norm_shiftScalarParity_sub_near_le {M k p : ℕ} {d t : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M) :
    ‖shiftScalarParity M k p d-shiftScalarNearParity M k p d t‖ ≤
      2*shiftScale d^t := by
  let s := shiftScale d
  let a (i : Fin k) := (M:ℝ)/2-i.val
  let v (i : Fin k) := if i.val%2 = p then s^(a i) else 0
  let w (i : Fin k) := if i.val%2 = p ∧ a i ≤ t then s^(a i) else 0
  let D := Matrix.diagonal v
  let Q := Matrix.diagonal w
  let T := shiftReflectionPower M k d * shiftSignMatrix k
  have hs : 0 < s := shiftScale_pos hd.le hd₁
  have hs₁ : s ≤ 1 := by
    change Real.sqrt ((1-d)/(1+d)) ≤ 1
    apply Real.sqrt_le_one.mpr
    exact (div_le_one (by linarith)).2 (by linarith)
  have ha (i : Fin k) : 0 ≤ a i := by
    have hi := i.isLt
    have h : (2:ℝ)*i.val ≤ M := by exact_mod_cast (show 2*i.val ≤ M by omega)
    dsimp [a]
    linarith
  have hwt (i : Fin k) : s^(a i) ≤ 1 := Real.rpow_le_one hs.le hs₁ (ha i)
  have hEntry (i j : Fin k) :
      shiftCore M k d i j = s^(a i)*shiftReflectionPower M k d i j*s^(a j) := by
    rw [shiftCore_eq_scaled_reflectionPower hd.le hd₁ hk]
    have hcast : ((M-(i.val+j.val):ℕ):ℝ) = a i+a j := by
      have hi := i.isLt
      have hj := j.isLt
      rw [Nat.cast_sub (show i.val+j.val ≤ M by omega), Nat.cast_add]
      dsimp [a]
      ring
    change s^(M-(i.val+j.val))*_ = _
    rw [← Real.rpow_natCast, hcast, Real.rpow_add hs]
    ring
  have hD : ‖D‖ ≤ 1 := by
    rw [show D = Matrix.diagonal v by rfl, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    dsimp [v]
    split_ifs
    · exact (le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg hs.le _))).trans (hwt i)
    · norm_num
  have hQ : ‖Q‖ ≤ 1 := by
    rw [show Q = Matrix.diagonal w by rfl, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    dsimp [w]
    split_ifs
    · exact (le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg hs.le _))).trans (hwt i)
    · norm_num
  have hJ : ‖shiftSignMatrix k‖ ≤ 1 := by
    rw [shiftSignMatrix, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; simp)
  have hT : ‖T‖ ≤ 1 := by
    have h := norm_shiftReflectionPower_le_one (show k ≤ M+1 by omega) hd.le hd₁.le
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul h hJ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hN : ‖D-Q‖ ≤ s^t := by
    change ‖Matrix.diagonal v-Matrix.diagonal w‖ ≤ _
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hs.le _)).2
    intro i
    change ‖(if i.val%2 = p then s^(a i) else 0) -
      (if i.val%2 = p ∧ a i ≤ t then s^(a i) else 0)‖ ≤ _
    by_cases hp : i.val%2 = p
    · by_cases hn : a i ≤ t
      · simp [hp,hn, Real.rpow_nonneg hs.le]
      · simpa [hp,hn, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)] using
          Real.rpow_le_rpow_of_exponent_ge hs hs₁ (le_of_lt (lt_of_not_ge hn))
    · simp [hp, Real.rpow_nonneg hs.le]
  have heD : D*T*D = shiftScalarParity M k p d := by
    ext i j
    simp only [D, T, shiftSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
      shiftScalarParity, Matrix.of_apply, v, hEntry]
    by_cases hi : i.val%2 = p <;> by_cases hj : j.val%2 = p <;> simp [hi,hj] <;> ring
  have heQ : Q*T*Q = shiftScalarNearParity M k p d t := by
    ext i j
    simp only [Q, T, shiftSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
      shiftScalarNearParity, Matrix.of_apply, w, hEntry, a]
    by_cases hi : i.val%2 = p <;> by_cases hj : j.val%2 = p <;>
      by_cases hi' : (M:ℝ)/2-i.val ≤ t <;> by_cases hj' : (M:ℝ)/2-j.val ≤ t <;>
      simp [hi,hj,hi',hj'] <;> ring
  rw [← heD, ← heQ,
    show D*T*D-Q*T*Q = (D-Q)*T*D+Q*T*(D-Q) by noncomm_ring]
  have hpart₁ : ‖(D-Q)*T*D‖ ≤ s^t := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hD).trans
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hN)
  have hpart₂ : ‖Q*T*(D-Q)‖ ≤ s^t := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans hN
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hQ)
  exact (norm_add_le _ _).trans ((add_le_add hpart₁ hpart₂).trans_eq (by ring))

/-- A bound on central entries controls the entire uncorrected parity block
after adding the two outer portions. -/
theorem norm_shiftScalarParity_le {M k p : ℕ} {d t C : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M) (hC : 0 ≤ C)
    (he : ∀ i j : Fin k, (M:ℝ)/2-i.val ≤ t → (M:ℝ)/2-j.val ≤ t →
      |shiftReflectionPower M k d i j| ≤ C) :
    ‖shiftScalarParity M k p d‖ ≤ C/(1-shiftScale d^4)+2*shiftScale d^t := by
  let A := shiftScalarParity M k p d
  let B := shiftScalarNearParity M k p d t
  have hnear : ‖B‖ ≤ C/(1-shiftScale d^4) := norm_shiftScalarNearParity_le hd hd₁ hk hC he
  have houter : ‖A-B‖ ≤ 2*shiftScale d^t := norm_shiftScalarParity_sub_near_le hd hd₁ hk
  calc
    ‖A‖ = ‖B+(A-B)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖B‖+‖A-B‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hnear houter

/-- Recombine the two parity classes to bound the symmetric part of the
uncorrected signed coefficient matrix. -/
theorem norm_realMatrixSymmetricPart_shiftCore_le {M k : ℕ} {d t C : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M) (hC : 0 ≤ C)
    (he : ∀ i j : Fin k, (M:ℝ)/2-i.val ≤ t → (M:ℝ)/2-j.val ≤ t →
      |shiftReflectionPower M k d i j| ≤ C) :
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤
      C/(1-shiftScale d^4)+2*shiftScale d^t := by
  let A := realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)
  let c (i : Fin k) : Bool := decide (Even i.val)
  have hs := (shiftScale_pos hd.le hd₁).le
  have hs₁ : shiftScale d < 1 := by
    change Real.sqrt ((1-d)/(1+d)) < 1
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    rw [one_pow]
    exact (div_lt_one (by linarith)).2 (by linarith)
  have hpos : 0 < 1-shiftScale d^4 := by
    have h := pow_lt_pow_left₀ hs₁ hs (show (4:ℕ) ≠ 0 by decide)
    rw [one_pow] at h
    linarith
  have hc (i : Fin k) (b : Bool) : c i = b ↔ i.val%2 = if b then 0 else 1 := by
    cases b <;> simp [c, Nat.even_iff] <;> omega
  have hzero (i j : Fin k) (h : c i ≠ c j) : A i j = 0 := by
    change realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k) i j = 0
    rw [realMatrixSymmetricPart_shiftCore_parity]
    apply ite_eq_right
    intro hv
    apply h
    simp [c, hv]
  change ‖A‖ ≤ _
  apply norm_le_of_matrixColor_bounds c (by positivity) hzero
  intro b
  have hkeep : keepMatrixColor c b A = shiftScalarParity M k (if b then 0 else 1) d := by
    ext i j
    simp only [keepMatrixColor, shiftScalarParity, Matrix.of_apply, ← hc]
    by_cases h : c i = b ∧ c j = b
    · have hpar : Even i.val ↔ Even j.val := by
        have h' := h.1.trans h.2.symm
        simpa only [c, decide_eq_decide] using h'
      simp [h, A, realMatrixSymmetricPart_shiftCore_parity, hpar]
    · simp [h]
  rw [hkeep]
  exact norm_shiftScalarParity_le hd hd₁ hk hC he

#print axioms norm_shiftScalarParity_sub_near_le
#print axioms norm_shiftScalarParity_le
#print axioms norm_realMatrixSymmetricPart_shiftCore_le

end Nuttall
