import Nuttall.ShiftSymmetricParity
import Nuttall.ShiftMatrixEnvelope

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

/-- A single parity class skips every other diagonal weight. -/
theorem shift_parityGeometricWeight_sum_le (k p : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val%2 = p), (s^(k-1-i.val))^2) ≤
      1/(1-s^4) := by
  let S := Finset.univ.filter (fun i : Fin k => i.val%2 = p)
  let f (i : Fin k) := (k-1-i.val)/2
  have hinj : Set.InjOn f S := by
    intro i hi j hj h
    have hp₁ := (Finset.mem_filter.mp hi).2
    have hp₂ := (Finset.mem_filter.mp hj).2
    have hi' := i.isLt
    have hj' := j.isLt
    dsimp [f] at h
    apply Fin.ext
    omega
  have hsum :
      (∑ i ∈ S, (s^(k-1-i.val))^2) ≤ ∑ j ∈ Finset.range k, (s^4)^j := by
    apply Finset.sum_le_sum_of_injOn f hinj
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      apply Finset.mem_range.mpr
      have hi' := i.isLt
      dsimp [f]
      omega
    · intro i hi
      rw [← pow_mul, ← pow_mul]
      apply pow_le_pow_of_le_one hs hs₁.le
      dsimp [f]
      omega
    · intro j hj hi
      positivity
  refine hsum.trans ?_
  have hsp : s^4 < 1 := by
    have h := pow_lt_pow_left₀ hs₁ hs (show (4:ℕ) ≠ 0 by decide)
    simpa only [one_pow] using h
  apply (le_div_iff₀ (sub_pos.2 hsp)).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (pow_nonneg hs _) _)

/-- The Frobenius calculation for a matrix supported on one parity class. -/
theorem norm_le_of_parity_entry_envelope {k p : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {s C : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) (hC : 0 ≤ C)
    (hzero : ∀ i j : Fin k, (i.val%2 ≠ p ∨ j.val%2 ≠ p) → A i j = 0)
    (hentry : ∀ i j : Fin k, |A i j| ≤ C*s^(k-1-i.val)*s^(k-1-j.val)) :
    ‖A‖ ≤ C/(1-s^4) := by
  let v (i : Fin k) := if i.val%2 = p then s^(k-1-i.val) else 0
  have hnorm := norm_matrix_le_of_entry_envelope A v hC (fun i j => by
    by_cases hi : i.val%2 = p <;> by_cases hj : j.val%2 = p
    · simpa only [v, ite_eq_left hi, ite_eq_left hj] using hentry i j
    · simp [v, hi, hj, hzero i j (Or.inr hj)]
    · simp [v, hi, hj, hzero i j (Or.inl hi)]
    · simp [v, hi, hj, hzero i j (Or.inl hi)])
  have hb : (∑ i : Fin k, (v i)^2) ≤ 1/(1-s^4) := by
    have hh := shift_parityGeometricWeight_sum_le k p hs hs₁
    rw [Finset.sum_filter] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val%2 = p <;> simp [v,h]
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hb hC).trans_eq (by ring))

/-- The squared-summable central compression of the signed shift matrix
on one parity class, extended by zero to the full index type. -/
noncomputable def shiftScalarNearParity (M k p : ℕ) (d t : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if i.val%2 = p ∧ j.val%2 = p ∧
      (M:ℝ)/2-i.val ≤ t ∧ (M:ℝ)/2-j.val ≤ t
    then shiftCore M k d i j * (-1:ℝ)^j.val else 0

/-- The central operator-norm estimate from a uniform bound on the
entries of the orthogonal symmetric power in the central square. -/
theorem norm_shiftScalarNearParity_le {M k p : ℕ} {d t C : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M) (hC : 0 ≤ C)
    (hentry : ∀ i j : Fin k, (M:ℝ)/2-i.val ≤ t → (M:ℝ)/2-j.val ≤ t →
      |shiftReflectionPower M k d i j| ≤ C) :
    ‖shiftScalarNearParity M k p d t‖ ≤ C/(1-shiftScale d^4) := by
  let s := shiftScale d
  have hs := (shiftScale_pos hd.le hd₁).le
  have hs₁ : s < 1 := by
    change Real.sqrt ((1-d)/(1+d)) < 1
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    rw [one_pow]
    exact (div_lt_one (by linarith)).2 (by linarith)
  apply norm_le_of_parity_entry_envelope (p := p) _ hs hs₁ hC
  · intro i j h
    rcases h with hi | hj
    · simp [shiftScalarNearParity,hi]
    · simp [shiftScalarNearParity,hj]
  · intro i j
    simp only [shiftScalarNearParity, Matrix.of_apply]
    split_ifs with h
    · rw [abs_mul, abs_neg_one_pow, mul_one,
        shiftCore_eq_scaled_reflectionPower hd.le hd₁ hk, abs_mul, abs_of_nonneg (pow_nonneg hs _)]
      have he : (k-1-i.val)+(k-1-j.val) ≤ M-(i.val+j.val) := by
        have hi := i.isLt
        have hj := j.isLt
        omega
      have hpow := pow_le_pow_of_le_one hs hs₁.le he
      change s^(M-(i.val+j.val))*|shiftReflectionPower M k d i j| ≤ _
      calc
        _ ≤ s^((k-1-i.val)+(k-1-j.val))*C :=
          mul_le_mul hpow (hentry i j h.2.2.1 h.2.2.2) (abs_nonneg _) (pow_nonneg hs _)
        _ = _ := by rw [pow_add]; ring
    · rw [abs_zero]
      positivity

#print axioms shift_parityGeometricWeight_sum_le
#print axioms norm_le_of_parity_entry_envelope
#print axioms norm_shiftScalarNearParity_le

end Nuttall
