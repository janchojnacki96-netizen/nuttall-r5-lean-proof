import Nuttall.ShiftDeterminantMargin
import Nuttall.ShiftFirstKnotNorm
import Nuttall.ShiftFirstKnotCorrection
import Nuttall.ShiftCoreNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

private theorem firstKnot_unshifted_distance_lt_half {l : ℕ} (hl : 2 ≤ l)
    {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 3/8) :
    ‖correctedShiftCore (2*l-1) (l+1) u 0-shiftSignMatrix (l+1)‖ < 1/2 := by
  let M := 2*l-1
  let k := l+1
  let J := shiftSignMatrix k
  let V := shiftCorrectionMatrix M k 0
  have hM : (M:ℝ)+1 = 2*(l:ℝ) := by
    have h : M+1 = 2*l := by dsimp [M]; omega
    exact_mod_cast h
  change ‖(shiftCore M k 0 - (u/((M:ℝ)+1)) •
    (V*shiftCore M k 0+shiftCore M k 0*V.transpose))-J‖ < 1/2
  have hk : k ≤ M+1 := by dsimp [k, M]; omega
  rw [shiftCore_zero M k hk, hM, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact norm_firstKnot_unshifted_perturbation_lt_half hl hu hu₁

private theorem thetaKnot_two_bounds : 0 ≤ thetaKnot 2 ∧ thetaKnot 2 ≤ 3/8 := by
  unfold thetaKnot
  constructor
  · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  · norm_num
    linarith only [Real.log_two_lt_d9]

/-- The limiting unshifted matrix has the required left-hand sign. -/
theorem firstKnot_left_limit_pos {l : ℕ} (hl : 2 ≤ l) :
    0 < (-1:ℝ)^((l+1)*l/2) *
      (correctedShiftCore (2*l-1) (l+1) (thetaKnot 2) 0).det := by
  have hnear := firstKnot_unshifted_distance_lt_half hl
    thetaKnot_two_bounds.1 thetaKnot_two_bounds.2
  simpa using signed_det_pos_of_norm_sub_shiftSignMatrix_lt _
    (hnear.trans (by norm_num : (1:ℝ)/2 < 1))

/-- The fully shifted summand vanishes on the leading block. -/
theorem firstKnot_shifted_leading_zero {l : ℕ} (hl : 1 ≤ l) (u : ℝ)
    (i j : Fin l) : correctedShiftCore (2*l-1) (l+1) u 1 i.castSucc j.castSucc = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have h₁ : i.castSucc.val ≠ l := by simpa using ne_of_lt hi
  have h₂ : i.castSucc.val+j.castSucc.val ≠ 2*l-1 := by
    simp only [Fin.val_castSucc]
    omega
  have hi' : i.castSucc ≠ Fin.last l := fun h => h₁ (congrArg Fin.val h)
  simp only [correctedShiftCore, shiftCore_one_firstKnot_correction hl, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.single_apply_of_row_ne hi'.symm, smul_zero, sub_zero,
    shiftCore_one_firstKnot_entries hl, h₁, h₂, false_and, ite_false]

/-- The leading block of the right-hand matrix is also within one half
of its alternating diagonal. -/
theorem firstKnot_right_leading_distance_lt_half {l : ℕ} (hl : 2 ≤ l)
    {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 3/8) :
    ‖(correctedShiftCore (2*l-1) (l+1) u 0 +
      (Real.sqrt 2)⁻¹ • correctedShiftCore (2*l-1) (l+1) u 1).submatrix
        Fin.castSucc Fin.castSucc - shiftSignMatrix l‖ < 1/2 := by
  let A := correctedShiftCore (2*l-1) (l+1) u
  let f : Fin l ↪ Fin (l+1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have hA : (A 0 + (Real.sqrt 2)⁻¹ • A 1).submatrix f f = (A 0).submatrix f f := by
    ext i j
    simp [A, f, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      firstKnot_shifted_leading_zero (by omega : 1 ≤ l)]
  have hJ : (shiftSignMatrix (l+1)).submatrix f f = shiftSignMatrix l := by
    ext i j
    simp [f, shiftSignMatrix, Matrix.submatrix_apply, Matrix.diagonal_apply, Fin.castSucc_inj]
  change ‖(A 0 + (Real.sqrt 2)⁻¹ • A 1).submatrix f f - shiftSignMatrix l‖ < 1/2
  rw [hA, ← hJ]
  change ‖(A 0-shiftSignMatrix (l+1)).submatrix f f‖ < 1/2
  exact (norm_submatrix_le _ f).trans_lt (firstKnot_unshifted_distance_lt_half hl hu hu₁)

/-- The fully shifted summand contributes only its last two entries to
the last column. -/
theorem firstKnot_shifted_off_diagonal {l : ℕ} (hl : 1 ≤ l) (u : ℝ) (i : Fin l) :
    correctedShiftCore (2*l-1) (l+1) u 1 i.castSucc (Fin.last l) =
      if i.val = l-1 then 1 else 0 := by
  have hi := i.isLt
  have h₁ : i.castSucc.val ≠ l := by simpa using ne_of_lt hi
  have h₂ : i.castSucc.val + (Fin.last l).val = 2*l-1 ↔ i.val = l-1 := by
    simp only [Fin.val_castSucc, Fin.val_last]
    omega
  have hi' : i.castSucc ≠ Fin.last l := fun h => h₁ (congrArg Fin.val h)
  simp only [correctedShiftCore, shiftCore_one_firstKnot_correction hl, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.single_apply_of_row_ne hi'.symm, smul_zero, sub_zero,
    shiftCore_one_firstKnot_entries hl, h₁, h₂, false_and, ite_false]

/-- Each unshifted off-diagonal entry in the last column is bounded by u/N. -/
theorem firstKnot_unshifted_off_diagonal_abs_le {l : ℕ} (hl : 2 ≤ l)
    {u : ℝ} (hu : 0 ≤ u) (j : Fin l) :
    |correctedShiftCore (2*l-1) (l+1) u 0 j.castSucc (Fin.last l)| ≤ u/(2*(l:ℝ)) := by
  let M := 2*l-1
  let k := l+1
  let i := Fin.last l
  let j' := j.castSucc
  let J := shiftSignMatrix k
  let V := shiftCorrectionMatrix M k 0
  let q := u/(2*(l:ℝ))
  have hlt : j' < i := j.isLt
  have hne : j' ≠ i := ne_of_lt hlt
  have hk : k ≤ M+1 := by dsimp [k, M]; omega
  have hM : (M:ℝ)+1 = 2*(l:ℝ) := by
    have h : M+1 = 2*l := by dsimp [M]; omega
    exact_mod_cast h
  have hV₀ : V j' i = 0 := by
    rw [show V j' i = shiftTriangular M k j' i from shiftCorrectionMatrix_off_diag 0 hne]
    simp [shiftTriangular, not_le.mpr hlt]
  have hV₁ : |V i j'| ≤ 1 := by
    have h := firstKnot_shiftTriangular_bounds (by omega : 1 ≤ l) i j'
    rw [show V i j' = shiftTriangular M k i j' from shiftCorrectionMatrix_off_diag 0 hne.symm]
    rw [abs_of_nonneg h.1]
    exact h.2
  change |correctedShiftCore M k u 0 j' i| ≤ q
  rw [correctedShiftCore, shiftCore_zero M k hk, hM]
  change |(J-q • (V*J+J*V.transpose)) j' i| ≤ q
  simp only [J, shiftSignMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ hne,
    Matrix.transpose_apply, smul_eq_mul, hV₀, zero_mul, zero_add, zero_sub, abs_neg, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hq : 0 ≤ q := by dsimp [q]; positivity
  rw [abs_of_nonneg hq]
  exact mul_le_of_le_one_right hq hV₁

/-- The last off-diagonal column of the right-hand matrix has norm below √3/2. -/
theorem firstKnot_right_column_norm_lt {l : ℕ} (hl : 2 ≤ l)
    {u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 3/8) :
    ‖WithLp.toLp 2 (fun j : Fin l =>
      (correctedShiftCore (2*l-1) (l+1) u 0 +
        (Real.sqrt 2)⁻¹ • correctedShiftCore (2*l-1) (l+1) u 1) j.castSucc (Fin.last l))‖
      < Real.sqrt 3/2 := by
  let A := correctedShiftCore (2*l-1) (l+1) u
  let b : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => A 0 j.castSucc (Fin.last l))
  let j₀ : Fin l := ⟨l-1, by omega⟩
  let e : EuclideanSpace ℝ (Fin l) := EuclideanSpace.single j₀ 1
  let q := u/(2*(l:ℝ))
  let s := Real.sqrt 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₂ : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hlr : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb₀ : ‖b‖^2 ≤ (l:ℝ)*q^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin l, q^2 := by
        apply Finset.sum_le_sum
        intro j _
        apply (sq_le_sq).2
        simpa [b, A, q, abs_of_nonneg hq] using firstKnot_unshifted_off_diagonal_abs_le hl hu j
      _ = _ := by simp
  have hq₂ : (l:ℝ)*q^2 ≤ ((3/16)/s)^2 := by
    have hq' : q ≤ (3/16)/(l:ℝ) := calc
      _ ≤ (3/8)/(2*(l:ℝ)) := div_le_div_of_nonneg_right hu₁ (by positivity)
      _ = _ := by
        field_simp
        norm_num
    have hsq : q^2 ≤ ((3/16)/(l:ℝ))^2 :=
      (sq_le_sq₀ hq (by positivity)).2 hq'
    calc
      _ ≤ (l:ℝ)*((3/16)/(l:ℝ))^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (3/16)^2/(l:ℝ) := by field_simp
      _ ≤ (3/16)^2/(2:ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlr
      _ = ((3/16)/s)^2 := by rw [show ((3/16)/s)^2 = _ from div_pow _ _ _, hs₂]
  have hb : ‖b‖ ≤ (3/16)/s :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hb₀.trans hq₂)
  have he : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hv : WithLp.toLp 2 (fun j : Fin l =>
      (A 0 + s⁻¹ • A 1) j.castSucc (Fin.last l)) = b+s⁻¹ • e := by
    ext j
    have hje : j = j₀ ↔ j.val = l-1 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    simp [b, e, PiLp.single_apply, Matrix.add_apply, Matrix.smul_apply, A,
      firstKnot_shifted_off_diagonal (by omega : 1 ≤ l), hje]
  have hconstant : (3/16)/s+s⁻¹ < Real.sqrt 3/2 := by
    have h₃ : (Real.sqrt 3/2)^2 = (3:ℝ)/4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    rw [h₃, show (3/16)/s+s⁻¹ = (19/16)/s by ring, div_pow, hs₂]
    norm_num
  change ‖WithLp.toLp 2 (fun j : Fin l =>
    (A 0 + s⁻¹ • A 1) j.castSucc (Fin.last l))‖ < _
  rw [hv]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  exact (add_le_add hb le_rfl).trans_lt hconstant

/-- The lower-right diagonal of the right-hand limiting matrix. -/
theorem firstKnot_right_last_entry {l : ℕ} (hl : 2 ≤ l) (he : Even l) (u : ℝ) :
    (correctedShiftCore (2*l-1) (l+1) u 0 +
      (Real.sqrt 2)⁻¹ • correctedShiftCore (2*l-1) (l+1) u 1) (Fin.last l) (Fin.last l) =
        1-u/(2*(l:ℝ))-(2*(l:ℝ)+2*(u/(2*(l:ℝ))))/Real.sqrt 2 := by
  let M := 2*l-1
  let k := l+1
  let i := Fin.last l
  have hk : k ≤ M+1 := by dsimp [k, M]; omega
  have hM : (M:ℝ)+1 = 2*(l:ℝ) := by
    have h : M+1 = 2*l := by dsimp [M]; omega
    exact_mod_cast h
  have hpow : (-1:ℝ)^i.val = 1 := he.neg_one_pow
  have hJ : shiftSignMatrix k i i = 1 := by
    simpa only [shiftSignMatrix, Matrix.diagonal_apply_eq] using hpow
  change (correctedShiftCore M k u 0 + (Real.sqrt 2)⁻¹ • correctedShiftCore M k u 1) i i = _
  rw [Matrix.add_apply, Matrix.smul_apply, correctedShiftCore, correctedShiftCore,
    shiftCore_zero M k hk, shiftCore_one_firstKnot_correction (by omega : 1 ≤ l), hM]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hC : shiftCore M k 1 i i = -2*(l:ℝ) := by
    simp [M, k, i, shiftCore_one_firstKnot_entries (by omega : 1 ≤ l)]
  have hV : shiftCorrectionMatrix M k 0 i i = 1/2 := by
    rw [shiftCorrectionMatrix_diag hk]
    norm_num
  have h₁ : (shiftCorrectionMatrix M k 0 * shiftSignMatrix k) i i = 1/2 := by
    rw [shiftSignMatrix, Matrix.mul_diagonal]
    rw [hV, hpow, mul_one]
  have h₂ : (shiftSignMatrix k * (shiftCorrectionMatrix M k 0).transpose) i i = 1/2 := by
    rw [shiftSignMatrix, Matrix.diagonal_mul, Matrix.transpose_apply]
    rw [hpow, hV, one_mul]
  rw [hC, hJ, h₁, h₂]
  simp only [i, Matrix.single_apply, eq_self, and_self, ite_true, div_eq_mul_inv]
  ring

theorem firstKnot_right_last_entry_lt {l : ℕ} (hl : 2 ≤ l) (he : Even l)
    {u : ℝ} (hu : 0 ≤ u) :
    (correctedShiftCore (2*l-1) (l+1) u 0 +
      (Real.sqrt 2)⁻¹ • correctedShiftCore (2*l-1) (l+1) u 1) (Fin.last l) (Fin.last l) <
        -(3/2) := by
  rw [firstKnot_right_last_entry hl he]
  have hlr : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hq : 0 ≤ u/(2*(l:ℝ)) := by positivity
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs' : Real.sqrt 2 < 3/2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmain : 5/2 < (2*(l:ℝ)+2*(u/(2*(l:ℝ))))/Real.sqrt 2 := by
    apply (lt_div_iff₀ hs).2
    linarith only [hlr, hq, hs']
  linarith only [hq,hmain]

private theorem det_eq_leading_mul_scalar_schur {l : ℕ}
    (A : Matrix (Fin (l+1)) (Fin (l+1)) ℝ) (hsym : A.transpose = A)
    (hunit : IsUnit (A.submatrix Fin.castSucc Fin.castSucc).det) :
    let B := A.submatrix Fin.castSucc Fin.castSucc
    let b : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => A j.castSucc (Fin.last l))
    A.det = B.det * (A (Fin.last l) (Fin.last l) -
      inner ℝ b (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B⁻¹ b)) := by
  classical
  let B := A.submatrix Fin.castSucc Fin.castSucc
  let v (j : Fin l) := A j.castSucc (Fin.last l)
  let b : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 v
  let C : Matrix (Fin l) (Fin 1) ℝ := Matrix.of (fun j _ => v j)
  let c := A (Fin.last l) (Fin.last l)
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ => c)
  let e : Fin l ⊕ Fin 1 ≃ Fin (l+1) := finSumFinEquiv
  have htail (j : Fin 1) : Fin.natAdd l j = Fin.last l := by
    apply Fin.ext
    have hj := j.isLt
    simp only [Fin.val_natAdd, Fin.val_last]
    omega
  have hsym' (i j : Fin (l+1)) : A i j = A j i := by
    have h := congrArg (fun M : Matrix (Fin (l+1)) (Fin (l+1)) ℝ => M j i) hsym
    exact h
  have hblocks : A.submatrix e e = Matrix.fromBlocks B C C.transpose D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simp [e, C, v, htail, Matrix.submatrix_apply]
      rfl
    · simp [e, C, v, htail, Matrix.submatrix_apply]
      exact hsym' _ _
    · simp [e, D, c, htail, Matrix.submatrix_apply]
  let _ : Invertible B := Matrix.invertibleOfIsUnitDet _ hunit
  change A.det = B.det * (c-inner ℝ b (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B⁻¹ b))
  rw [← Matrix.det_submatrix_equiv_self e A, hblocks, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv]
  congr 1
  rw [Matrix.det_unique, Matrix.inner_toEuclideanCLM]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    C, D, Matrix.of_apply, Matrix.mulVec, dotProduct, b]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem signed_exponent_succ_of_even {l : ℕ} (hl : 1 ≤ l) (he : Even l) :
    (-1:ℝ)^((l+1)*l/2) = (-1:ℝ)^(l*(l-1)/2) := by
  have hprod : (l+1)*l = l*(l-1)+l*2 := by
    rw [mul_comm (l+1) l, ← Nat.mul_add]
    congr 1
    omega
  rw [hprod, Nat.add_mul_div_right _ _ (by decide), pow_add, he.neg_one_pow, mul_one]

private theorem shiftSignMatrix_euclidean_isometry (l : ℕ) (x : EuclideanSpace ℝ (Fin l)) :
    ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) (shiftSignMatrix l) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  change ((WithLp.ofLp (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
    (shiftSignMatrix l) x)) j)^2 = ((WithLp.ofLp x) j)^2
  rw [Matrix.ofLp_toEuclideanCLM, shiftSignMatrix, Matrix.mulVec_diagonal, mul_pow]
  have h : (((-1:ℝ)^j.val)^2) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [h, one_mul]

private theorem correctedShiftCore_transpose_of {M k : ℕ} (u d : ℝ)
    (h : (shiftCore M k d).transpose = shiftCore M k d) :
    (correctedShiftCore M k u d).transpose = correctedShiftCore M k u d := by
  simp only [correctedShiftCore, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, h]
  rw [add_comm (shiftCore M k d * (shiftCorrectionMatrix M k d).transpose)]

/-- The right-hand limit has negative signed determinant for even l. -/
theorem firstKnot_right_limit_neg {l : ℕ} (hl : 2 ≤ l) (he : Even l) :
    (-1:ℝ)^((l+1)*l/2) *
      (correctedShiftCore (2*l-1) (l+1) (thetaKnot 2) 0 +
        (Real.sqrt 2)⁻¹ • correctedShiftCore (2*l-1) (l+1) (thetaKnot 2) 1).det < 0 := by
  let M := 2*l-1
  let k := l+1
  let u := thetaKnot 2
  let H := correctedShiftCore M k u 0 + (Real.sqrt 2)⁻¹ • correctedShiftCore M k u 1
  let B := H.submatrix Fin.castSucc Fin.castSucc
  let b : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => H j.castSucc (Fin.last l))
  let E := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  have hB : ‖B-shiftSignMatrix l‖ < 1/2 :=
    firstKnot_right_leading_distance_lt_half hl thetaKnot_two_bounds.1 thetaKnot_two_bounds.2
  have hpos := signed_det_pos_of_norm_sub_shiftSignMatrix_lt B (hB.trans (by norm_num))
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.2 (fun h => by simp [h] at hpos)
  have hright (x : EuclideanSpace ℝ (Fin l)) : E B (E B⁻¹ x) = x := by
    have h := congrArg E (Matrix.mul_nonsing_inv B hunit)
    simp only [map_mul, map_one] at h
    exact congrArg (fun T : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) => T x) h
  have hclose : ‖E B-E (shiftSignMatrix l)‖ ≤ 1/2 := by
    rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
    exact hB.le
  have hinv := firstKnot_inverse_norm_le_two (E (shiftSignMatrix l)) (E B) (E B⁻¹)
    (shiftSignMatrix_euclidean_isometry l) hright hclose
  have hb : ‖b‖ < Real.sqrt 3/2 :=
    firstKnot_right_column_norm_lt hl thetaKnot_two_bounds.1 thetaKnot_two_bounds.2
  have hc : H (Fin.last l) (Fin.last l) < -(3/2) :=
    firstKnot_right_last_entry_lt hl he thetaKnot_two_bounds.1
  have hschur := firstKnot_schur_neg_of_bounds b (E B⁻¹) hc hb hinv
  have hk : k ≤ M+1 := by dsimp [k, M]; omega
  have hC₀ : (shiftCore M k 0).transpose = shiftCore M k 0 := by
    rw [shiftCore_zero M k hk, shiftSignMatrix, Matrix.diagonal_transpose]
  have hC₁ : (shiftCore M k 1).transpose = shiftCore M k 1 := by
    ext i j
    dsimp only [M,k]
    rw [Matrix.transpose_apply, shiftCore_one_firstKnot_entries (by omega : 1 ≤ l),
      shiftCore_one_firstKnot_entries (by omega : 1 ≤ l)]
    simp only [and_comm, Nat.add_comm j.val i.val]
  have hsym : H.transpose = H := by
    simp only [H, Matrix.transpose_add, Matrix.transpose_smul,
      correctedShiftCore_transpose_of u 0 hC₀, correctedShiftCore_transpose_of u 1 hC₁]
  change (-1:ℝ)^((l+1)*l/2) * H.det < 0
  rw [signed_exponent_succ_of_even (by omega) he, det_eq_leading_mul_scalar_schur H hsym hunit,
    ← mul_assoc]
  exact mul_neg_of_pos_of_neg hpos hschur

#print axioms firstKnot_left_limit_pos
#print axioms firstKnot_right_leading_distance_lt_half
#print axioms firstKnot_shifted_off_diagonal
#print axioms firstKnot_unshifted_off_diagonal_abs_le
#print axioms firstKnot_right_column_norm_lt
#print axioms firstKnot_right_last_entry_lt
#print axioms firstKnot_right_limit_neg

end Nuttall
