import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- An arithmetic scaling of the coefficients factors out of a
Toeplitz minor with the exact exponents: one scalar per row and n
powers of the geometric parameter per row. Negative indices are
allowed in the coefficient function. -/
theorem toeplitzDet_scale_coefficients (a : ℤ → ℝ) (c q : ℝ)
    (hq : q ≠ 0) (n r : ℕ) :
    (Matrix.of (fun i j : Fin r =>
      c*q^((n:ℤ)+(j.val:ℤ)-(i.val:ℤ))*a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det =
      c^r*q^(n*r)*(Matrix.of (fun i j : Fin r => a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det := by
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ))
  let v (i : Fin r) : ℝ := q^(-(i.val:ℤ))
  let w (i : Fin r) : ℝ := q^(i.val:ℤ)
  have he : Matrix.of (fun i j : Fin r =>
      c*q^((n:ℤ)+(j.val:ℤ)-(i.val:ℤ))*a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ))) =
      (c*q^n) • (Matrix.diagonal v*A*Matrix.diagonal w) := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,
      Matrix.mul_diagonal,A,v,w]
    rw [sub_eq_add_neg,zpow_add₀ hq,zpow_add₀ hq,zpow_natCast]
    ring
  have hc : (∏ i : Fin r, v i)*(∏ i : Fin r, w i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    dsimp [v,w]
    rw [← zpow_add₀ hq,neg_add_cancel,zpow_zero]
  rw [he,Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    Fintype.card_fin,mul_pow,← pow_mul]
  change c^r*q^(n*r)*(((∏ i : Fin r,v i)*A.det)*(∏ i : Fin r,w i)) = c^r*q^(n*r)*A.det
  rw [show ((∏ i : Fin r,v i)*A.det)*(∏ i : Fin r,w i) =
    ((∏ i : Fin r,v i)*(∏ i : Fin r,w i))*A.det by ring,hc,one_mul]

#print axioms toeplitzDet_scale_coefficients

end Nuttall
