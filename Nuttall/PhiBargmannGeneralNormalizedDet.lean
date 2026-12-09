import Nuttall.PhiBargmannRealBlockInterop
import Nuttall.PhiBargmannTailSumBound
import Nuttall.PhiGeneralTailNormalized
import Nuttall.PhiRankEightNormalizedSign

namespace Nuttall

open scoped Matrix.Norms.Frobenius

noncomputable section

/-- The diagonal of alternating signs preserves the Frobenius norm
because right multiplication only changes column signs. -/
theorem phiSign_mul_right_frobenius {p : ℕ} (E : Matrix (Fin p) (Fin p) ℝ) :
    ‖E*phiRankEightSign p‖ = ‖E‖ := by
  rw [frobenius_norm_eq_sqrt_matrixFrobeniusSq,frobenius_norm_eq_sqrt_matrixFrobeniusSq]
  congr 1
  unfold matrixFrobeniusSq
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  simp only [phiRankEightSign,Matrix.mul_diagonal,mul_pow]
  have h : ((-1:ℝ)^j.val)^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [h,mul_one]

/-- At the general-rank cutoff the signed normalized theta matrix
has positive determinant. A separate jet identity transfers this
result to the original Hankel matrix. -/
theorem phiBargmann_generalNormalized_det_pos {p : ℕ} {X : ℝ}
    (hX : 144 ≤ X) (hp : (p:ℝ)+2 ≤ X) :
    0 < ((phiRankEightTerm p X 1 + ∑' k : ℕ, phiRankEightTerm p X (((k:ℝ)+2)^2)) *
      phiRankEightSign p).det := by
  let G (k : ℕ) := phiRankEightGaussianMatrix p X (((k:ℝ)+2)^2)
  have hpX : (p:ℝ) ≤ X := by linarith
  have hG (k : ℕ) : ‖G k‖ ≤ 3*Real.exp (-(((k:ℝ)+2)^2/12)*X) := by
    have hq : 4 ≤ ((k:ℝ)+2)^2 := by
      have hk := Nat.cast_nonneg (α:=ℝ) k
      nlinarith only [hk, sq_nonneg (k:ℝ)]
    dsimp [G]
    rw [← phiBargmannRealBlock_eq_gaussianMatrix]
    exact phiBargmannRealBlock_norm_le p hq hpX
  have H := (phiBargmann_tailNorm_summable_lt_one hX hpX (phiRankEightShift p)
    (phiRankEightShift_mul_transpose p) G hG).2
  let E := ∑' k : ℕ, phiRankEightTerm p X (((k:ℝ)+2)^2)
  have hE : ‖E‖ < 1 := H
  rw [add_mul,phiRankEightFirstTerm_signed_eq p (by linarith)]
  apply phi_general_normalized_det_of_frobenius_tail hp
  rw [← frobenius_norm_eq_sqrt_matrixFrobeniusSq,phiSign_mul_right_frobenius]
  exact hE

#print axioms phiBargmann_generalNormalized_det_pos

end
end Nuttall
