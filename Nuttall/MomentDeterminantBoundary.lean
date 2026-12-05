import Nuttall.MomentDeterminantWedge
import Nuttall.FirstWronskian
import Mathlib.LinearAlgebra.Matrix.Block

namespace Nuttall

theorem thetaEvenMoment_pos (j : ℤ) (hj : 0 ≤ j) : 0 < thetaEvenMoment j := by
  rw [← thetaEvenTailMoment_eq_moment, thetaEvenTailMoment, if_neg (not_lt_of_ge hj)]
  exact psi_pos _ _ le_rfl

/-- At shift zero the Toeplitz matrix is upper triangular. This case is
common to all unbounded-order positivity strips of the preprint. -/
theorem thetaMomentDeterminant_shift_zero (r : ℕ) :
    thetaMomentDeterminant 0 r = (thetaEvenMoment 0)^r := by
  unfold thetaMomentDeterminant
  have H : (Matrix.of (fun i j : Fin r =>
      thetaEvenMoment (((0:ℕ):ℤ) + j.val-i.val))).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    have h : ((0:ℕ):ℤ) + (j.val:ℤ)-(i.val:ℤ) < 0 := by omega
    simp only [Matrix.of_apply,thetaEvenMoment,if_pos h]
  rw [Matrix.det_of_isUpperTriangular H]
  simp only [Matrix.of_apply, Nat.cast_zero, zero_add, sub_self, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem thetaMomentDeterminant_pos_shift_zero (r : ℕ) :
    0 < thetaMomentDeterminant 0 r := by
  rw [thetaMomentDeterminant_shift_zero]
  exact pow_pos (thetaEvenMoment_pos 0 le_rfl) _

theorem thetaMomentDeterminant_rank_one (n : ℕ) :
    thetaMomentDeterminant n 1 = thetaEvenMoment (n:ℤ) := by
  rw [thetaMomentDeterminant, Matrix.det_fin_one]
  simp

theorem thetaMomentDeterminant_pos_rank_one (n : ℕ) :
    0 < thetaMomentDeterminant n 1 := by
  rw [thetaMomentDeterminant_rank_one]
  exact thetaEvenMoment_pos _ (Int.natCast_nonneg n)

#print axioms thetaMomentDeterminant_pos_shift_zero
#print axioms thetaMomentDeterminant_pos_rank_one

end Nuttall
