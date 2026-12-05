import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Real.Basic

/-! Block determinant identities for the critical operator in §2. -/

namespace Nuttall.LimitTwo

open Matrix

/-- The determinant quotient in the monic-operator row elimination step
(2.1). The hypotheses identify the rows after the differential operator has
been expanded at a fixed point: the lower coefficient block is unit lower
triangular, and the transformed old columns vanish. -/
theorem criticalJet_det_quotient {q k : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (B : Matrix (Fin q) (Fin k) ℝ)
    (C X : Matrix (Fin k) (Fin q) ℝ) (D L : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.det ≠ 0) (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hvanish : X * A + L * C = 0) :
    (X * B + L * D).det = (fromBlocks A B C D).det / A.det := by
  classical
  have hLdet : L.det = 1 := by rw [det_of_isLowerTriangular L hL]; simp [hdiag]
  let T := fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 X L
  have hT : T.det = 1 := by simp [T, det_fromBlocks_zero₁₂, hLdet]
  have hmul : T * fromBlocks A B C D = fromBlocks A B 0 (X * B + L * D) := by
    dsimp only [T]
    rw [fromBlocks_multiply, hvanish]
    simp
  have heq := congrArg Matrix.det hmul
  rw [det_mul, hT, one_mul, det_fromBlocks_zero₂₁] at heq
  rw [eq_div_iff hA, mul_comm, ← heq]

/-- At one point the remainder after solving for the old columns is the
Schur complement. This also applies to the coalescence calculation in §2. -/
theorem criticalJet_schur_quotient {q k : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (B : Matrix (Fin q) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin q) ℝ) (D : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.det ≠ 0) :
    (D - C * A⁻¹ * B).det = (fromBlocks A B C D).det / A.det := by
  classical
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  rw [eq_div_iff hA, mul_comm, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

#print axioms criticalJet_det_quotient
#print axioms criticalJet_schur_quotient

end Nuttall.LimitTwo
