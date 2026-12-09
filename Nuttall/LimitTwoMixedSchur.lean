import Nuttall.LimitTwoJetBlocks
import Mathlib.Tactic.LinearCombination

/-! A two-column Schur calculation for the mixed-minor route to §2. -/

namespace Nuttall.LimitTwo

open Matrix

/-- If the four Schur entries are the four singly bordered minors divided
by the base determinant, then the doubly bordered minor obeys the mixed
Desnanot–Jacobi relation. The order of the rows and columns is intentional:
the remaining rows are (x, derivative N), and the columns (derivative N, y). -/
theorem mixedBorder_schur_product {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin 2) ℝ)
    (V : Matrix (Fin 2) (Fin q) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) {X Y B E : ℝ}
    (hX : (W - V * A⁻¹ * U) 0 0 = X / A.det)
    (hB : (W - V * A⁻¹ * U) 0 1 = B / A.det)
    (hE : (W - V * A⁻¹ * U) 1 0 = E / A.det)
    (hY : (W - V * A⁻¹ * U) 1 1 = Y / A.det) :
    A.det * (fromBlocks A U V W).det = X * Y - B * E := by
  have hh := criticalJet_schur_quotient A U V W hA
  rw [Matrix.det_fin_two, hX, hB, hE, hY] at hh
  field_simp [hA] at hh
  linear_combination -hh

/-- The sub-border picked by row i and column j, retaining all base rows
and columns. -/
noncomputable def mixedSingleBorder {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin 2) ℝ)
    (V : Matrix (Fin 2) (Fin q) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) : Matrix (Fin q ⊕ Fin 1) (Fin q ⊕ Fin 1) ℝ :=
  fromBlocks A (U.submatrix id (fun _ => j))
    (V.submatrix (fun _ => i) id) (W.submatrix (fun _ => i) (fun _ => j))

theorem mixedSingleBorder_det_div {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin 2) ℝ)
    (V : Matrix (Fin 2) (Fin q) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) (i j : Fin 2) :
    (W - V * A⁻¹ * U) i j = (mixedSingleBorder A U V W i j).det / A.det := by
  have hh := criticalJet_schur_quotient A
      (U.submatrix id (fun _ : Fin 1 => j))
      (V.submatrix (fun _ : Fin 1 => i) id)
      (W.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) hA
  rw [Matrix.det_fin_one] at hh
  simpa [mixedSingleBorder, Matrix.sub_apply, Matrix.mul_apply] using hh

theorem mixedBorder_det_identity {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin 2) ℝ)
    (V : Matrix (Fin 2) (Fin q) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) :
    A.det * (fromBlocks A U V W).det =
      (mixedSingleBorder A U V W 0 0).det * (mixedSingleBorder A U V W 1 1).det -
      (mixedSingleBorder A U V W 0 1).det * (mixedSingleBorder A U V W 1 0).det :=
  mixedBorder_schur_product A U V W hA
    (mixedSingleBorder_det_div A U V W hA 0 0)
    (mixedSingleBorder_det_div A U V W hA 0 1)
    (mixedSingleBorder_det_div A U V W hA 1 0)
    (mixedSingleBorder_det_div A U V W hA 1 1)

#print axioms mixedBorder_schur_product
#print axioms mixedBorder_det_identity

end Nuttall.LimitTwo
