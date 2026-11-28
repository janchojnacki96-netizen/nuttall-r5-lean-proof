import Nuttall.ShiftHankelPower
import Nuttall.ShiftHankelTruncation
import Nuttall.ShiftedMomentDerivatives

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- The matrix (A_d) of one summand with the correction included. -/
noncomputable def correctedShiftCore (M k : ℕ) (u d : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  shiftCore M k d - (u/(M+1)) •
    (shiftCorrectionMatrix M k d * shiftCore M k d +
      shiftCore M k d * (shiftCorrectionMatrix M k d).transpose)

private theorem normalizedShiftCoefficients_const_mul (M k : ℕ) (q : ℝ) (P : (ℝ[X])[X]) :
    normalizedShiftCoefficients M k (C (C q) * P) = q • normalizedShiftCoefficients M k P := by
  ext i j
  simp only [normalizedShiftCoefficients, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    coeff_C_mul, mul_div_assoc]

private theorem hankelPowerPolynomial_block {M k : ℕ} (hk : k ≤ M+1) (u d : ℝ) :
    ShiftCoeffEq k
      (shiftHankelPolynomial M k u (hankelPowerMatrixTruncated M k (u*(1-d))))
      (C (C (u^M / (M.factorial : ℝ))) * (bilinearPolynomial (1-d) d d (-(1+d)))^M) := by
  intro i j
  simp only [coeff_C_mul]
  exact hankelPowerMatrixTruncated_coeff hk u d i j

/-- The shift congruence also works when the base power matrix is
zero-truncated, including at the critical block size. -/
theorem shiftHankel_power_difference_congruence {M k : ℕ} (hk : k ≤ M+1) (u d : ℝ) :
    let s := u*(1-d)
    let S := shiftHankelBasis M k u
    S * (hankelPowerMatrixTruncated M k s - hankelPowerMatrixTruncated (M+1) k s) * S.transpose =
      (u^M / (M.factorial : ℝ)) • correctedShiftCore M k u d := by
  let s := u*(1-d)
  let B := bilinearPolynomial (1-d) d d (-(1+d))
  let q := u^M / (M.factorial : ℝ)
  let G : (ℝ[X])[X] := shiftGeometricPrefix k * C (shiftGeometricPrefix k)
  have hk' : k ≤ M+1 := by omega
  change shiftHankelBasis M k u *
      (hankelPowerMatrixTruncated M k s - hankelPowerMatrixTruncated (M+1) k s) *
        (shiftHankelBasis M k u).transpose = _
  rw [← normalizedShiftCoefficients_hankelPolynomial, shiftHankelPolynomial_sub]
  have hbase := hankelPowerPolynomial_block hk u d
  have hnext := hankelPowerPolynomial_block (M := M+1) (k := k) (by omega) u d
  have hprefix := (shiftHankelPolynomial_succ_prefix hk' u (hankelPowerMatrixTruncated (M+1) k s)).symm
  have hcorr := (geometricPrefix_shiftForm (k := k) d (B^M)).mul (C (C (u^(M+1) / ((M+1).factorial : ℝ))))
  have hf : u^(M+1) / ((M+1).factorial : ℝ) = q * (u/(M+1)) := by
    dsimp [q]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  have hp :
      ShiftCoeffEq k (shiftHankelPolynomial M k u (hankelPowerMatrixTruncated (M+1) k s))
        (C (C (q*(u/(M+1)))) * (shiftCorrectionMultiplier k d * B^M)) := by
    have h := hprefix.trans (hnext.mul G)
    have he : G * (C (C (u^(M+1) / ((M+1).factorial : ℝ))) * B^(M+1)) =
        C (C (u^(M+1) / ((M+1).factorial : ℝ))) * (G * (B * B^M)) := by
      rw [pow_succ B M]
      ac_rfl
    rw [he] at h
    exact (h.trans hcorr).trans (by rw [hf]; exact fun _ _ => rfl)
  have h := (hbase.sub hp).normalized M
  rw [h]
  change normalizedShiftCoefficients M k (C (C q) * B^M -
    C (C (q*(u/(M+1)))) * (shiftCorrectionMultiplier k d * B^M)) = _
  rw [show C (C q) * B^M - C (C (q*(u/(M+1)))) * (shiftCorrectionMultiplier k d * B^M) =
      C (C q) * (B^M - C (C (u/(M+1))) * (shiftCorrectionMultiplier k d * B^M)) by
    simp only [map_mul]; ring, normalizedShiftCoefficients_const_mul,
    normalized_shifted_polynomial_with_correction hk']
  rfl

/-- For an individual summand, the triangular transform of the Hankel
matrix of tail weights is the corrected coefficient matrix times (u^M/M!). -/
theorem shiftHankel_single_congruence {M k : ℕ} (hk : 2*(k-1) ≤ M) (u d : ℝ) :
    let H := Matrix.of fun a b : Fin k => tailMomentWeight (M-(a.val+b.val)) (u*(1-d))
    let S := shiftHankelBasis M k u
    S * H * S.transpose = (u^M / (M.factorial : ℝ)) • correctedShiftCore M k u d := by
  let s := u*(1-d)
  have hentry : (Matrix.of fun (a b : Fin k) => tailMomentWeight (M-(a.val+b.val)) s) =
      hankelPowerMatrix M k s - hankelPowerMatrix (M+1) k s := by
    ext a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [Matrix.of_apply, Matrix.sub_apply, hankelPowerMatrix, tailMomentWeight]
    rw [show M-(a.val+b.val)+1 = (M+1)-(a.val+b.val) by omega]
  change shiftHankelBasis M k u *
      (Matrix.of fun a b : Fin k => tailMomentWeight (M-(a.val+b.val)) s) *
        (shiftHankelBasis M k u).transpose = _
  rw [hentry, ← hankelPowerMatrixTruncated_eq hk,
    ← hankelPowerMatrixTruncated_eq (M := M+1) (by omega)]
  exact shiftHankel_power_difference_congruence (by omega) u d

/-- At the first omitted integration level, the shifted Hankel matrix has
entry minus one at the critical corner for each unweighted summand. -/
theorem shiftHankel_firstKnot_single_congruence {l : ℕ} (hl : 1 ≤ l) (u d : ℝ) :
    let M := 2*l-1
    let H := Matrix.of fun a b : Fin (l+1) =>
      if a.val = l ∧ b.val = l then (-1:ℝ)
      else tailMomentWeight (M-(a.val+b.val)) (u*(1-d))
    let S := shiftHankelBasis M (l+1) u
    S * H * S.transpose = (u^M / (M.factorial : ℝ)) • correctedShiftCore M (l+1) u d := by
  let M := 2*l-1
  let s := u*(1-d)
  have hentry : (Matrix.of fun a b : Fin (l+1) =>
      if a.val = l ∧ b.val = l then (-1:ℝ)
      else tailMomentWeight (M-(a.val+b.val)) s) =
      hankelPowerMatrixTruncated M (l+1) s - hankelPowerMatrixTruncated (M+1) (l+1) s := by
    ext a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [Matrix.of_apply, Matrix.sub_apply, hankelPowerMatrixTruncated]
    by_cases h : a.val = l ∧ b.val = l
    · have hdeg : a.val+b.val = M+1 := by dsimp [M]; omega
      rw [ite_eq_left h, hdeg]
      simp
    · have hdeg : a.val+b.val ≤ M := by dsimp [M]; omega
      have hdeg' : a.val+b.val ≤ M+1 := by omega
      simp only [ite_eq_right h, ite_eq_left hdeg, ite_eq_left hdeg', tailMomentWeight]
      rw [show M-(a.val+b.val)+1 = (M+1)-(a.val+b.val) by omega]
  change shiftHankelBasis M (l+1) u *
      (Matrix.of fun a b : Fin (l+1) =>
        if a.val = l ∧ b.val = l then (-1:ℝ) else tailMomentWeight (M-(a.val+b.val)) s) *
        (shiftHankelBasis M (l+1) u).transpose = _
  rw [hentry]
  exact shiftHankel_power_difference_congruence (by dsimp [M]; omega) u d

/-- The Hankel matrix of the shifted moments appearing after reversing the Wronskian columns. -/
noncomputable def shiftedMomentHankel (M k : ℕ) (u : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => shiftedMoment (M-(a.val+b.val)) u

/-- The corrected matrices summed over precisely the active theta indices. -/
noncomputable def summedCorrectedShiftCore (M k : ℕ) (u : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ n ∈ activeThetaIndices u,
    (Real.sqrt (n : ℝ))⁻¹ • correctedShiftCore M k u (thetaKnot n / u)

/-- The entire shifted Hankel block transforms to the sum of corrected matrices. -/
theorem shiftHankel_congruence {M k : ℕ} (hk : 2*(k-1) ≤ M) {u : ℝ} (hu : 0 < u) :
    let S := shiftHankelBasis M k u
    S * shiftedMomentHankel M k u * S.transpose =
      (u^M / (M.factorial : ℝ)) • summedCorrectedShiftCore M k u := by
  let H (n : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a b =>
    tailMomentWeight (M-(a.val+b.val)) (u-thetaKnot n)
  have hmat : shiftedMomentHankel M k u =
      ∑ n ∈ activeThetaIndices u, (Real.sqrt (n : ℝ))⁻¹ • H n := by
    ext i j
    simp only [shiftedMomentHankel, Matrix.of_apply, shiftedMoment_eq_sum_active, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, H, div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro n _
    exact mul_comm _ _
  change shiftHankelBasis M k u * shiftedMomentHankel M k u * (shiftHankelBasis M k u).transpose = _
  rw [hmat, summedCorrectedShiftCore]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have heq : u*(1-thetaKnot n/u) = u-thetaKnot n := by field_simp
  have h := shiftHankel_single_congruence hk u (thetaKnot n/u)
  simp only [heq] at h
  rw [show shiftHankelBasis M k u * H n * (shiftHankelBasis M k u).transpose = _ from h]
  simp only [smul_smul, mul_comm ((Real.sqrt (n : ℝ))⁻¹)]

/-- The critical Hankel block has the derivative beyond the moment
index in its last diagonal entry. -/
noncomputable def shiftedMomentFirstKnotHankel (l : ℕ) (u : ℝ) :
    Matrix (Fin (l+1)) (Fin (l+1)) ℝ :=
  Matrix.of fun a b =>
    if a.val = l ∧ b.val = l then -∑ n ∈ activeThetaIndices u, (1:ℝ)/Real.sqrt (n:ℝ)
    else shiftedMoment (2*l-1-(a.val+b.val)) u

theorem shiftHankel_firstKnot_congruence {l : ℕ} (hl : 1 ≤ l) {u : ℝ} (hu : 0 < u) :
    let M := 2*l-1
    let S := shiftHankelBasis M (l+1) u
    S * shiftedMomentFirstKnotHankel l u * S.transpose =
      (u^M / (M.factorial : ℝ)) • summedCorrectedShiftCore M (l+1) u := by
  let M := 2*l-1
  let H (n : ℕ) : Matrix (Fin (l+1)) (Fin (l+1)) ℝ := Matrix.of fun a b =>
    if a.val = l ∧ b.val = l then (-1:ℝ)
    else tailMomentWeight (M-(a.val+b.val)) (u-thetaKnot n)
  have hmat : shiftedMomentFirstKnotHankel l u =
      ∑ n ∈ activeThetaIndices u, (Real.sqrt (n : ℝ))⁻¹ • H n := by
    ext i j
    simp only [shiftedMomentFirstKnotHankel, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, H]
    by_cases h : i.val = l ∧ j.val = l
    · simp [h, one_div, Finset.sum_neg_distrib]
    · simp only [ite_eq_right h, shiftedMoment_eq_sum_active, div_eq_mul_inv]
      apply Finset.sum_congr rfl
      intro n _
      exact mul_comm _ _
  change shiftHankelBasis M (l+1) u * shiftedMomentFirstKnotHankel l u *
      (shiftHankelBasis M (l+1) u).transpose = _
  rw [hmat, summedCorrectedShiftCore]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have heq : u*(1-thetaKnot n/u) = u-thetaKnot n := by field_simp
  have h := shiftHankel_firstKnot_single_congruence hl u (thetaKnot n/u)
  simp only [heq] at h
  rw [show shiftHankelBasis M (l+1) u * H n * (shiftHankelBasis M (l+1) u).transpose = _ from h]
  simp only [smul_smul, mul_comm ((Real.sqrt (n : ℝ))⁻¹)]

private theorem shiftHankel_det_pos_iff {M k : ℕ} (hk : k ≤ M+1)
    {u : ℝ} (hu : 0 < u) (c : ℝ) (X Y : Matrix (Fin k) (Fin k) ℝ)
    (hcongr : let S := shiftHankelBasis M k u
      S * X * S.transpose = (u^M / (M.factorial : ℝ)) • Y) :
    0 < c * X.det ↔ 0 < c * Y.det := by
  let S := shiftHankelBasis M k u
  have hs : 0 < S.det := det_shiftHankelBasis_pos hk hu
  have hq : 0 < (u^M / (M.factorial : ℝ))^k := by positivity
  have h := congrArg Matrix.det hcongr
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at h
  change S.det * X.det * S.det =
    (u^M / (M.factorial : ℝ))^k * Y.det at h
  have hc : S.det * (c * X.det) * S.det =
      (u^M / (M.factorial : ℝ))^k * (c * Y.det) := by
    rw [show S.det * (c * X.det) * S.det =
      c * (S.det * X.det * S.det) by ring, h]
    ring
  rw [← mul_pos_iff_of_pos_left hs, ← mul_pos_iff_of_pos_right hs, hc,
    mul_pos_iff_of_pos_left hq]

/-- The positive basis determinant and positive scalar preserve the sign. -/
theorem shiftedMomentHankel_weighted_det_pos_iff {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {u : ℝ} (hu : 0 < u) (c : ℝ) :
    0 < c * (shiftedMomentHankel M k u).det ↔ 0 < c * (summedCorrectedShiftCore M k u).det :=
  shiftHankel_det_pos_iff (by omega) hu c _ _ (shiftHankel_congruence hk hu)

theorem shiftedMomentFirstKnotHankel_weighted_det_pos_iff {l : ℕ} (hl : 1 ≤ l)
    {u : ℝ} (hu : 0 < u) (c : ℝ) :
    0 < c * (shiftedMomentFirstKnotHankel l u).det ↔
      0 < c * (summedCorrectedShiftCore (2*l-1) (l+1) u).det :=
  shiftHankel_det_pos_iff (by omega) hu c _ _ (shiftHankel_firstKnot_congruence hl hu)

#print axioms shiftHankel_firstKnot_single_congruence
#print axioms shiftHankel_firstKnot_congruence
#print axioms shiftedMomentFirstKnotHankel_weighted_det_pos_iff
#print axioms shiftHankel_single_congruence
#print axioms shiftHankel_congruence
#print axioms shiftedMomentHankel_weighted_det_pos_iff

end Nuttall
