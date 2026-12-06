import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace Nuttall

open Matrix

/-- A zero corner, in either direction, lets us split the determinant
of the ordered finite section at the cut. -/
theorem sector_det_of_zero_corner {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin (a+b)) (Fin (a+b)) R)
    (h : (∀ i : Fin a, ∀ j : Fin b, M (Fin.castAdd b i) (Fin.natAdd a j)=0) ∨
      (∀ i : Fin b, ∀ j : Fin a, M (Fin.natAdd a i) (Fin.castAdd b j)=0)) :
    M.det = (M.submatrix (Fin.castAdd b) (Fin.castAdd b)).det *
      (M.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let A := M.submatrix (Fin.castAdd b) (Fin.castAdd b)
  let B := M.submatrix (Fin.castAdd b) (Fin.natAdd a)
  let C := M.submatrix (Fin.natAdd a) (Fin.castAdd b)
  let D := M.submatrix (Fin.natAdd a) (Fin.natAdd a)
  have he : M.submatrix e e = Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  change M.det = A.det*D.det
  rw [← Matrix.det_submatrix_equiv_self e M,he]
  rcases h with hu|hl
  · have hb : B=0 := by ext i j; exact hu i j
    rw [hb,Matrix.det_fromBlocks_zero₁₂]
  · have hc : C=0 := by ext i j; exact hl i j
    rw [hc,Matrix.det_fromBlocks_zero₂₁]

/-- At a cut with no gap in either off-diagonal direction, two
strictly increasing integer index lists agree on this consecutive pair. -/
theorem sector_no_gap_eq_pair {x x' y y' : ℤ}
    (hx : x<x') (hy : y<y') (h₁ : y'≤x+1) (h₂ : x'≤y+1) :
    y=x ∧ y'=x' ∧ x'=x+1 := by omega

#print axioms sector_det_of_zero_corner
#print axioms sector_no_gap_eq_pair

end Nuttall
