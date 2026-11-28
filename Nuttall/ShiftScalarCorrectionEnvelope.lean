import Nuttall.ShiftMatrixEnvelope
import Nuttall.ShiftTriangularDecay
import Nuttall.ShiftCoreNorm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.Fin

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

/-- The Frobenius majorant for a lower triangular correction with uniform
diagonal size and entries of magnitude at most one below it. -/
theorem norm_shiftScalarTriangular_weighted_le {k : ℕ}
    (V : Matrix (Fin k) (Fin k) ℝ) {s δ : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (hdiag : ∀ i, V i i = δ)
    (hbelow : ∀ i j, j < i → |V i j| ≤ 1)
    (habove : ∀ i j, i < j → V i j = 0) :
    ‖V * Matrix.diagonal (fun i => s^(k-1-i.val))‖ ≤
      Real.sqrt (δ^2/(1-s^2)+s^2/(1-s^2)^2) := by
  let w (j : Fin k) := s^(k-1-j.val)
  apply (norm_matrix_le_sqrt_sum_sq _).trans
  apply Real.sqrt_le_sqrt
  have hcol (j : Fin k) : (∑ i : Fin k, (V i j)^2) ≤ δ^2 + ((k-1-j.val:ℕ):ℝ) := by
    calc
      _ ≤ ∑ i : Fin k, ((if i = j then δ^2 else 0)+(if j < i then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        rcases lt_trichotomy i j with h | rfl | h
        · simp [habove i j h,h.ne,not_lt_of_ge h.le]
        · simp [hdiag]
        · have hb := pow_le_pow_left₀ (abs_nonneg _) (hbelow i j h) 2
          simpa only [sq_abs, one_pow, ite_eq_right h.ne', ite_eq_left h, zero_add] using hb
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
        simp
  calc
    _ = ∑ j : Fin k, (∑ i : Fin k, (V i j)^2)*(w j)^2 := by
      rw [Finset.sum_comm]
      simp only [Matrix.mul_diagonal, mul_pow, Finset.sum_mul, w]
    _ ≤ ∑ j : Fin k, (δ^2+((k-1-j.val:ℕ):ℝ))*(w j)^2 := by
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))
    _ = δ^2*(∑ j : Fin k, (w j)^2) + ∑ j ∈ Finset.range k, (j:ℝ)*(s^2)^j := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((k-1-j:ℕ):ℝ)*(s^(k-1-j))^2)]
      calc
        _ = ∑ j ∈ Finset.range k, ((k-1-j:ℕ):ℝ)*(s^2)^(k-1-j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← pow_mul, ← pow_mul, mul_comm (k-1-j)]
        _ = _ := Finset.sum_range_reflect (fun j : ℕ => (j:ℝ)*(s^2)^j) k
    _ ≤ _ := by
      have hx : ‖s^2‖ < 1 := by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [one_pow] using pow_lt_pow_left₀ hs₁ hs (show (2:ℕ) ≠ 0 by decide)
      have hsum := hasSum_coe_mul_geometric_of_norm_lt_one hx
      have hw : (∑ j ∈ Finset.range k, (j:ℝ)*(s^2)^j) ≤ s^2/(1-s^2)^2 := by
        rw [← hsum.tsum_eq]
        exact hsum.summable.sum_le_tsum _ (fun j _ => by positivity)
      rw [div_eq_mul_inv, ← one_div]
      exact add_le_add (mul_le_mul_of_nonneg_left (shift_geometricWeight_sum_le k hs hs₁)
        (sq_nonneg _)) hw

/-- The thin correction bound for the binomially normalized triangular factor. -/
theorem norm_shiftCorrectionMatrix_diagWeight_le {M k : ℕ} {d : ℝ}
    (hM : 2*(k-1) ≤ M) (hd : 0 < d) (hd₁ : d < 1) :
    let s := shiftScale d
    ‖shiftCorrectionMatrix M k d * Matrix.diagonal
      (fun i : Fin k => s^(k-1-i.val))‖ ≤
      Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) := by
  let s := shiftScale d
  have hK : k ≤ M+1 := by omega
  have hs := (shiftScale_pos hd.le hd₁).le
  have hs₁ : s < 1 := by
    change Real.sqrt ((1-d)/(1+d)) < 1
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    rw [one_pow]
    exact (div_lt_one (by linarith)).2 (by linarith)
  change _ ≤ Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)
  have hS : 1-s^2 ≠ 0 := by
    have h := pow_lt_pow_left₀ hs₁ hs (show (2:ℕ) ≠ 0 by decide)
    rw [one_pow] at h
    linarith
  rw [show (1-d)^2/(4*(1-s^2)) = ((1-d)/2)^2/(1-s^2) by
    field_simp [hS]
    ring]
  apply norm_shiftScalarTriangular_weighted_le _ hs hs₁ (shiftCorrectionMatrix_diag hK d)
  · intro i j h
    rw [abs_of_nonneg (shiftCorrectionMatrix_entry_nonneg hK hd₁.le i j),
      shiftCorrectionMatrix_off_diag d h.ne']
    exact (shiftTriangular_entry_le_gaussian hM i j).trans
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg ((i.val:ℝ)-j.val))) (by positivity)))
  · intro i j h
    simp only [shiftCorrectionMatrix_off_diag d h.ne, shiftTriangular, Matrix.of_apply,
      ite_eq_right (not_le_of_gt h)]

/-- The two weighted correction terms keep the residual contraction factor. -/
theorem norm_shiftScalarCorrection_terms_le {M k : ℕ} {d : ℝ}
    (hM : 2*(k-1) ≤ M) (hd : 0 < d) (hd₁ : d < 1) :
    let s := shiftScale d
    let V := shiftCorrectionMatrix M k d
    let C := shiftCore M k d
    ‖V*C+C*V.transpose‖ ≤
      2*s^(M-2*(k-1))*Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) := by
  let s := shiftScale d
  let V := shiftCorrectionMatrix M k d
  let C := shiftCore M k d
  let D := Matrix.diagonal fun i : Fin k => s^(k-1-i.val)
  let T := shiftReflectionPower M k d
  let e := s^(M-2*(k-1))
  let w := Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)
  have hs := (shiftScale_pos hd.le hd₁).le
  have hs₁ : s ≤ 1 := by
    change Real.sqrt ((1-d)/(1+d)) ≤ 1
    exact Real.sqrt_le_one.mpr ((div_le_one (by linarith)).2 (by linarith))
  have he : 0 ≤ e := pow_nonneg hs _
  have hD : ‖D‖ ≤ 1 := by
    rw [show D = Matrix.diagonal (fun i : Fin k => s^(k-1-i.val)) by rfl,
      Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    rw [Real.norm_of_nonneg (pow_nonneg hs _)]
    exact pow_le_one₀ hs hs₁
  have hT : ‖T‖ ≤ 1 := norm_shiftReflectionPower_le_one (by omega) hd.le hd₁.le
  have hV : ‖V*D‖ ≤ w := norm_shiftCorrectionMatrix_diagWeight_le hM hd hd₁
  have htrans : ‖D*V.transpose‖ = ‖V*D‖ := by
    rw [show D*V.transpose = (V*D).transpose by
      rw [Matrix.transpose_mul]; simp [D],
      ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hleft : ‖V*(D*T*D)‖ ≤ w := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hD).trans
      ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hV)))
  have hright : ‖(D*T*D)*V.transpose‖ ≤ w := by
    rw [Matrix.mul_assoc (D*T) D]
    have hdT : ‖D*T‖ ≤ 1 :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hT).trans hD)
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hdT).trans (htrans.trans_le hV))
  have hcore : C = e • (D*T*D) := shiftCore_eq_diagonal_mul hd.le hd₁ hM
  change ‖V*C+C*V.transpose‖ ≤ 2*e*w
  rw [hcore, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, norm_smul, Real.norm_of_nonneg he]
  have hsum := (norm_add_le (V*(D*T*D)) ((D*T*D)*V.transpose)).trans (add_le_add hleft hright)
  exact (mul_le_mul_of_nonneg_left hsum he).trans_eq (by ring)

#print axioms norm_shiftScalarTriangular_weighted_le
#print axioms norm_shiftCorrectionMatrix_diagWeight_le
#print axioms norm_shiftScalarCorrection_terms_le

end Nuttall
