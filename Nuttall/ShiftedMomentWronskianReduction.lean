import Nuttall.ShiftHankelCongruence
import Nuttall.SignedTailDeterminant

namespace Nuttall

/-- The ordinary order-(k) Wronskian of the first (k) shifted moments,
with derivative orders indexing the rows. -/
noncomputable def shiftedMomentWronskian (L k : ℕ) (u : ℝ) : ℝ :=
  (Matrix.of (fun i j : Fin k =>
    iteratedDeriv i.val (shiftedMoment (L+j.val-1)) u)).det

theorem signed_shiftedMomentWronskian_eq_hankel {L k : ℕ} (hL : k ≤ L) {u : ℝ}
    (hu : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    (-1 : ℝ)^(k*(k-1)/2) * shiftedMomentWronskian L k u =
      (shiftedMomentHankel (L+k-2) k u).det := by
  let A := Matrix.of (fun i j : Fin k => iteratedDeriv i.val (shiftedMoment (L+j.val-1)) u)
  have hmat : A.submatrix id Fin.revPerm = shiftedMomentHankel (L+k-2) k u :=
    shiftedMoment_wronskian_reverse_columns hL hu
  have hsign : (((Equiv.Perm.sign (@Fin.revPerm k) : ℤˣ) : ℤ) : ℝ) =
      (-1 : ℝ)^(k*(k-1)/2) := by
    rw [sign_revPerm]
    norm_num [Units.val_pow_eq_pow_val]
  change (-1 : ℝ)^(k*(k-1)/2) * A.det = _
  rw [← hmat, Matrix.det_permute', hsign]

/-- Positivity of the ordinary moment Wronskian is the determinant
test for the corrected matrix with the sign of the column reversal. -/
theorem shiftedMomentWronskian_pos_iff {L k : ℕ} (hL : k ≤ L) {u : ℝ}
    (hu₀ : 0 < u) (hu : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian L k u ↔
      0 < (-1 : ℝ)^(k*(k-1)/2) * (summedCorrectedShiftCore (L+k-2) k u).det := by
  let ε := (-1 : ℝ)^(k*(k-1)/2)
  have hε : ε*ε = 1 := by
    dsimp [ε]
    rw [← mul_pow]
    norm_num
  have hW : shiftedMomentWronskian L k u = ε * (shiftedMomentHankel (L+k-2) k u).det := by
    rw [← signed_shiftedMomentWronskian_eq_hankel hL hu]
    change _ = ε * (ε * shiftedMomentWronskian L k u)
    rw [← mul_assoc, hε, one_mul]
  rw [hW]
  exact shiftedMomentHankel_weighted_det_pos_iff (by omega) hu₀ ε

private theorem shiftedMoment_firstKnot_reverse_columns {l : ℕ} (hl : 1 ≤ l) {u : ℝ}
    (hu : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    Matrix.of (fun i j : Fin (l+1) =>
      iteratedDeriv i.val (shiftedMoment (l+(Fin.rev j).val-1)) u) =
      shiftedMomentFirstKnotHankel l u := by
  ext i j
  simp only [shiftedMomentFirstKnotHankel, Matrix.of_apply, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val = l ∧ j.val = l
  · rw [ite_eq_left h, h.1, h.2]
    rw [show l+(l+1-(l+1))-1 = l-1 by omega]
    simpa only [show (l-1)+1 = l by omega] using
      (iteratedDeriv_shiftedMoment_degree_succ (l-1) hu)
  · rw [ite_eq_right h]
    have hidx : i.val ≤ l+(l+1-(j.val+1))-1 := by omega
    rw [iteratedDeriv_shiftedMoment hidx hu]
    congr 1
    omega

/-- At the critical level the sign of the ordinary Wronskian agrees with
the corrected determinant after the sign of column reversal. -/
theorem shiftedMomentWronskian_firstKnot_weighted_pos_iff {l : ℕ} (hl : 1 ≤ l) {u : ℝ}
    (hu₀ : 0 < u) (hu : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) (c : ℝ) :
    0 < c * shiftedMomentWronskian l (l+1) u ↔
      0 < c * (-1:ℝ)^((l+1)*l/2) * (summedCorrectedShiftCore (2*l-1) (l+1) u).det := by
  let A := Matrix.of (fun i j : Fin (l+1) =>
    iteratedDeriv i.val (shiftedMoment (l+j.val-1)) u)
  let ε := (-1:ℝ)^((l+1)*l/2)
  have hmat : A.submatrix id Fin.revPerm = shiftedMomentFirstKnotHankel l u :=
    shiftedMoment_firstKnot_reverse_columns hl hu
  have hsign : (((Equiv.Perm.sign (@Fin.revPerm (l+1)) : ℤˣ) : ℤ) : ℝ) = ε := by
    rw [sign_revPerm]
    norm_num [ε, Units.val_pow_eq_pow_val]
  have hε : ε*ε = 1 := by
    dsimp only [ε]
    rw [← mul_pow]
    norm_num
  have hW : shiftedMomentWronskian l (l+1) u = ε * (shiftedMomentFirstKnotHankel l u).det := by
    rw [← hmat, Matrix.det_permute', hsign]
    change A.det = ε*(ε*A.det)
    rw [← mul_assoc, hε, one_mul]
  rw [hW, ← mul_assoc]
  exact shiftedMomentFirstKnotHankel_weighted_det_pos_iff hl hu₀ (c*ε)

#print axioms shiftedMomentWronskian_firstKnot_weighted_pos_iff
#print axioms signed_shiftedMomentWronskian_eq_hankel
#print axioms shiftedMomentWronskian_pos_iff

end Nuttall
