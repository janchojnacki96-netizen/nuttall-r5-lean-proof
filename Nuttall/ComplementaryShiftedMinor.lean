import Nuttall.ComplementaryBlockMinor
import Mathlib.Logic.Equiv.Fin.Basic

namespace Nuttall

open Matrix

/-- Complementary minors after moving the desired columns to the front.
The sign is kept in the statement so it can later cancel the alternating
signs in the reciprocal Toeplitz coefficients. -/
theorem det_shiftedBlock_eq_complement {R : Type*} [CommRing R] {r n : ℕ}
    (M U : Matrix (Fin (r+n)) (Fin (r+n)) R)
    (hMU : M*U = 1) (σ : Equiv.Perm (Fin (r+n))) :
    (M.submatrix (Fin.castAdd n) (σ ∘ Fin.castAdd n)).det =
      ((Equiv.Perm.sign σ : ℤˣ) : R)*M.det*
        (U.submatrix (σ ∘ Fin.natAdd r) (Fin.natAdd r)).det := by
  let e : Fin r ⊕ Fin n ≃ Fin (r+n) := finSumFinEquiv
  let d := e.trans σ
  let B := M.submatrix e d
  let C := U.submatrix d e
  have HC : B*C = 1 := by
    dsimp only [B,C]
    rw [Matrix.submatrix_mul_equiv,hMU]
    simp
  have H := det_toBlocks₁₁_eq_det_mul_det_complement B C HC
  have hB : B.det = ((Equiv.Perm.sign σ : ℤˣ) : R)*M.det := by
    change ((M.submatrix id σ).submatrix e e).det = _
    rw [Matrix.det_submatrix_equiv_self,Matrix.det_permute']
  rw [hB] at H
  exact H

#print axioms det_shiftedBlock_eq_complement

end Nuttall
