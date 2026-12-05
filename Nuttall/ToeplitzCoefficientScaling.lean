import Nuttall.ShiftedToeplitzBlock
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- Row and column scaling of the shifted Toeplitz minor. The two
opposite products cancel, leaving precisely c^r d^(nr). -/
theorem shiftedToeplitzBlock_scaled_coefficients
    (a : ℤ → ℝ) (hneg : ∀ j<0,a j=0)
    (c d : ℝ) (hd : 0 < d) (n r : ℕ) :
    (shiftedToeplitzBlock (fun j => c*d^j*a (j:ℤ)) n r).det =
      c^r*d^(n*r)*(Matrix.of (fun i j : Fin r => a ((n:ℤ)+j.val-i.val))).det := by
  let A : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of (fun i j => a ((n:ℤ)+j.val-i.val))
  let v (i : Fin r) : ℝ := (c*d^n)*d^(-(i.val:ℤ))
  let w (j : Fin r) : ℝ := d^(j.val:ℤ)
  have he : shiftedToeplitzBlock (fun j => c*d^j*a (j:ℤ)) n r =
      Matrix.diagonal v * A * Matrix.diagonal w := by
    ext i j
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,A, v,w,shiftedToeplitzBlock]
    by_cases h : i.val ≤ n+j.val
    · have hJ : (((n+j.val-i.val):ℕ):ℤ) = (n:ℤ)+j.val-i.val := by omega
      rw [if_pos h,← zpow_natCast d (n+j.val-i.val),hJ,
        show (n:ℤ)+j.val-i.val = (n:ℤ)+(-(i.val:ℤ))+(j.val:ℤ) by ring,
        zpow_add₀ hd.ne',zpow_add₀ hd.ne',zpow_natCast]
      ring
    · have hJ : (n:ℤ)+j.val-i.val < 0 := by omega
      simp [if_neg h,hneg _ hJ]
  have hw (i : Fin r) : d^(-(i.val:ℤ))*w i = 1 := by
    dsimp only [w]
    rw [← zpow_add₀ hd.ne']
    simp
  have hp : (∏ i : Fin r,d^(-(i.val:ℤ)))*(∏ j,w j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => hw i)
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  simp only [v,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show (c^r*(d^n)^r)*(∏ i : Fin r,d^(-(i.val:ℤ)))*A.det*(∏ j,w j) =
    (c^r*(d^n)^r)*A.det*((∏ i : Fin r,d^(-(i.val:ℤ)))*(∏ j,w j)) by ring,
    hp,mul_one,← pow_mul]

#print axioms shiftedToeplitzBlock_scaled_coefficients

end Nuttall
