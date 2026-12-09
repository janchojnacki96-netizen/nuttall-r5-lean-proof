import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Nuttall.TripleDeterminantSymmetry
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Rev

namespace Nuttall

open scoped BigOperators

private theorem det_vander_pos {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ =>
    Finset.prod_pos fun j hj => sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

/-- The two reversals, in the left powers and in the density matrix,
have identical signs, and the remaining Vandermonde factors are positive. -/
theorem sra_ordered_integrand_pos {n : ℕ} (a : ℕ) {f : ℝ → ℝ}
    (hTP : ∀ x z : Fin n → ℝ, StrictMono x → StrictMono z → (∀ i, z i < x i) →
      0 < (Matrix.of (fun i j => f (x i-z j))).det)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hx₀ : ∀ i, 0 < x i) (hy₀ : ∀ i, 0 < y i) :
    0 < tripleDeterminant
      (fun i : Fin n => fun z => z^(Fin.rev i).val / ((Fin.rev i).val.factorial:ℝ))
      (fun j : Fin n => fun z => z^(a+j.val) / ((a+j.val).factorial:ℝ))
      (fun x y => f (x+y)) x y := by
  let L (i : Fin n) : ℝ := ((Fin.rev i).val.factorial:ℝ)⁻¹
  let R (j : Fin n) : ℝ := ((a+j.val).factorial:ℝ)⁻¹
  let W (i : Fin n) : ℝ := (y i)^a
  let z (i : Fin n) : ℝ := -y (Fin.rev i)
  let M := Matrix.of (fun i j : Fin n => f (x i-z j))
  have hz : StrictMono z := by
    intro i j hij
    exact neg_lt_neg (hy (Fin.rev_lt_rev.mpr hij))
  have hz₀ (i : Fin n) : z i < x i := by
    dsimp [z]
    linarith [hy₀ (Fin.rev i),hx₀ i]
  have hM : 0 < M.det := hTP x z hx hz hz₀
  have E1 : (Matrix.of (fun i j : Fin n =>
        (x j)^(Fin.rev i).val / ((Fin.rev i).val.factorial:ℝ))) =
      Matrix.diagonal L * (Matrix.vandermonde x).transpose.submatrix Fin.revPerm id := by
    ext i j
    simp [L,Matrix.diagonal_mul,Matrix.vandermonde_apply,div_eq_mul_inv,mul_comm]
  have E2 : (Matrix.of (fun i j : Fin n => f (x i+y j))) = M.submatrix id Fin.revPerm := by
    ext i j
    simp [M,z,sub_eq_add_neg]
  have E3 : (Matrix.of (fun i j : Fin n =>
        (y i)^(a+j.val) / ((a+j.val).factorial:ℝ))) =
      Matrix.diagonal W * Matrix.vandermonde y * Matrix.diagonal R := by
    ext i j
    simp [W,R,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.vandermonde_apply,div_eq_mul_inv,pow_add]
  have hL : 0 < ∏ i,L i := Finset.prod_pos fun i _ => by dsimp [L]; positivity
  have hR : 0 < ∏ j,R j := Finset.prod_pos fun j _ => by dsimp [R]; positivity
  have hW : 0 < ∏ i,W i := Finset.prod_pos fun i _ => pow_pos (hy₀ i) _
  have hxV := det_vander_pos x hx
  have hyV := det_vander_pos y hy
  rw [tripleDeterminant,E1,E2,E3,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_diagonal,Matrix.det_diagonal,Matrix.det_diagonal,Matrix.det_permute,
    Matrix.det_permute',Matrix.det_transpose]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
    simp [h] <;> positivity

#print axioms sra_ordered_integrand_pos

end Nuttall
