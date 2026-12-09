import Nuttall.PointWitnessArithmeticData
import Nuttall.MatrixPointResidual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators

private def castMatrix {ι : Type*} (A : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  A.map (Int.castRingHom ℝ)

private theorem castMatrix_apply {ι : Type*} (A : Matrix ι ι ℤ) (i j : ι) :
    castMatrix A i j = (A i j : ℝ) := rfl

private theorem castMatrix_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℤ) :
    castMatrix (A*B) = castMatrix A * castMatrix B := Matrix.map_mul

/-- The arithmetic replay certifies a sign only once every entry of the
actual matrix is known to lie within the declared integer error. No
approximation assertion is obtained from the arithmetic check itself. -/
theorem det_sign_of_check (d : PointWitnessArithmeticData) {q : ℕ}
    (h : d.check q = true) (A : Matrix (Fin d.dimension) (Fin d.dimension) ℝ)
    (herr : ∀ i j, |A i j-(d.b i j:ℝ)| ≤ (d.errorBound:ℝ)) :
    0 < (∏ i, (d.pivot i:ℝ))*A.det := by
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
  have hm (i : Fin d.dimension) : (Fintype.card (Fin d.dimension):ℝ)*
      ((d.rowBound:ℝ)*d.residualBound+d.errorBound*(d.rowBound:ℝ)^2) < |(C*B) i i*C i i| := by
    rw [Fintype.card_fin, hp]
    exact_mod_cast (hb i).2.2.1
  have H := pointCongruence_det_sign_of_residual C A B hC hB hcdiag
    (by positivity) (by positivity) (by positivity) hrow hres
    (by simpa only [B, castMatrix_apply] using herr) hm
  simpa only [hp] using H

#print axioms det_sign_of_check

end Nuttall.PointWitnessArithmeticData
