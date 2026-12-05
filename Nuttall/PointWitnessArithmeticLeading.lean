import Nuttall.PointWitnessArithmeticSoundness
import Nuttall.MatrixPointLeadingResidual
import Nuttall.PointWitnessArithmeticParity
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators

open private castMatrix castMatrix_apply castMatrix_mul from Nuttall.PointWitnessArithmeticSoundness

/-- The arithmetic replay certifies a sign only once every entry of the
actual matrix is known to lie within the declared integer error. No
approximation assertion is obtained from the arithmetic check itself. -/
theorem leading_det_sign_of_check (d : PointWitnessArithmeticData) {q p : ℕ}
    (h : d.check q = true) (hpn : p ≤ d.dimension) (A : Matrix (Fin d.dimension) (Fin d.dimension) ℝ)
    (herr : ∀ i j, |A i j-(d.b i j:ℝ)| ≤ (d.errorBound:ℝ)) :
    0 < (∏ i : Fin p, (d.pivot (Fin.castLE hpn i):ℝ)) *
      (A.submatrix (Fin.castLE hpn) (Fin.castLE hpn)).det := by
  obtain ⟨_, hb⟩ := d.bounds_of_check h
  let C := castMatrix d.c
  let B := castMatrix d.b
  have hp (i : Fin d.dimension) : (C*B) i i*C i i = (d.pivot i:ℝ) := by
    rw [show C*B = castMatrix d.f by exact (castMatrix_mul d.c d.b).symm]
    simp only [C, castMatrix_apply, pivot, Int.cast_mul]
  have hC : C.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change (d.c i j:ℝ) = 0
    simp [c, not_le_of_gt hij]
  have hB : B.transpose = B := by
    ext i j
    simp only [B, Matrix.transpose_apply, castMatrix_apply, b, Matrix.of_apply, add_comm]
  have hcdiag (i : Fin d.dimension) : C i i ≠ 0 := by
    intro hi
    have H := (hb i).2.2.1
    have H₀ : 0 ≤ (d.dimension:ℤ)*
      ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) := by positivity
    have hpos : 0 < |(d.pivot i:ℝ)| := by exact_mod_cast H₀.trans_lt H
    rw [← hp i, hi, mul_zero, abs_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hrow (i : Fin d.dimension) : (∑ j, |C i j|) ≤ (d.rowBound:ℝ) := by
    simp only [C, castMatrix_apply]
    exact_mod_cast (hb i).1
  have hres (i j : Fin d.dimension) (hj : j < i) :
      |(C*B) i j| ≤ (d.residualBound:ℝ) := by
    rw [show C*B = castMatrix d.f by exact (castMatrix_mul d.c d.b).symm, castMatrix_apply]
    exact_mod_cast (hb i).2.1 j hj
  have hm (i : Fin d.dimension) : (d.dimension:ℝ)*
      ((d.rowBound:ℝ)*d.residualBound+d.errorBound*(d.rowBound:ℝ)^2) < |(C*B) i i*C i i| := by
    rw [hp]
    exact_mod_cast (hb i).2.2.1
  have H := pointCongruence_leading_det_sign_of_residual hpn C A B hC hB hcdiag
    (by positivity) (by positivity) (by positivity) hrow hres
    (by simpa only [B, castMatrix_apply] using herr) hm
  simpa only [hp] using H

/-- Remove the positive dyadic input scale from the determinant sign. -/
theorem leading_det_sign_of_scaled_check (d : PointWitnessArithmeticData) {q p : ℕ}
    (h : d.check q = true) (hpn : p ≤ d.dimension)
    (A : Matrix (Fin d.dimension) (Fin d.dimension) ℝ)
    (herr : ∀ i j, |(d.scale:ℝ)*A i j-(d.b i j:ℝ)| ≤ (d.errorBound:ℝ)) :
    0 < (∏ i : Fin p, (d.pivot (Fin.castLE hpn i):ℝ)) *
      (A.submatrix (Fin.castLE hpn) (Fin.castLE hpn)).det := by
  let e := Fin.castLE hpn
  let s : ℝ := d.scale
  have H := leading_det_sign_of_check d h hpn (s • A) (by
    simpa only [s,Matrix.smul_apply,smul_eq_mul] using herr)
  change 0 < (∏ i : Fin p, (d.pivot (e i):ℝ)) * ((s • A).submatrix e e).det at H
  have he : (s • A).submatrix e e = s • (A.submatrix e e) := by
    ext i j
    rfl
  rw [he, Matrix.det_smul, mul_left_comm] at H
  have hs : 0 < s := by dsimp [s]; exact_mod_cast (d.bounds_of_check h).1
  exact (mul_pos_iff_of_pos_left (pow_pos hs _)).mp H

private theorem signed_det_agrees_of_pos (p : ℕ) {P D : ℝ} (h : 0 < P*D) :
    (0 < (-1:ℝ)^(p*(p-1)/2)*P → 0 < (-1:ℝ)^(p*(p-1)/2)*D) ∧
    ((-1:ℝ)^(p*(p-1)/2)*P < 0 → (-1:ℝ)^(p*(p-1)/2)*D < 0) := by
  rcases neg_one_pow_eq_or (R:=ℝ) (p*(p-1)/2) with H | H
  · rw [H,one_mul,one_mul]
    rcases (mul_pos_iff.mp h) with h' | h'
    · exact ⟨fun _ => h'.2, fun hn => False.elim (not_lt_of_ge h'.1.le hn)⟩
    · exact ⟨fun hp => False.elim (not_lt_of_ge h'.1.le hp), fun _ => h'.2⟩
  · simp only [H,neg_one_mul,neg_pos,neg_lt_zero]
    rcases (mul_pos_iff.mp h) with h' | h'
    · exact ⟨fun hn => False.elim (not_lt_of_ge h'.1.le hn), fun _ => h'.2⟩
    · exact ⟨fun _ => h'.2, fun hp => False.elim (not_lt_of_ge h'.1.le hp)⟩

/-- All smaller leading signed determinants are positive and the specified
leading signed determinant is negative. The sole real input is the
entrywise error bound for the scaled matrix. -/
theorem leading_det_signed_witness_of_scaled_check (d : PointWitnessArithmeticData) {k : ℕ}
    (h : d.check (k+1) = true) (hq : k+1 ≤ d.dimension)
    (A : Matrix (Fin d.dimension) (Fin d.dimension) ℝ)
    (herr : ∀ i j, |(d.scale:ℝ)*A i j-(d.b i j:ℝ)| ≤ (d.errorBound:ℝ)) :
    (∀ p : ℕ, ∀ hpk : p ≤ k,
      0 < (-1:ℝ)^(p*(p-1)/2) *
        (A.submatrix (Fin.castLE (hpk.trans (Nat.le_succ k) |>.trans hq))
          (Fin.castLE (hpk.trans (Nat.le_succ k) |>.trans hq))).det) ∧
    (-1:ℝ)^((k+1)*((k+1)-1)/2) *
      (A.submatrix (Fin.castLE hq) (Fin.castLE hq)).det < 0 := by
  constructor
  · intro p hpk
    exact (signed_det_agrees_of_pos p (leading_det_sign_of_scaled_check d h _ A herr)).1
      (signed_leading_pivot_product_pos d h (by omega) _)
  · exact (signed_det_agrees_of_pos (k+1) (leading_det_sign_of_scaled_check d h hq A herr)).2
      (signed_leading_pivot_product_neg d h hq)

#print axioms leading_det_signed_witness_of_scaled_check

end Nuttall.PointWitnessArithmeticData
