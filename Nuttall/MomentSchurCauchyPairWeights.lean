import Nuttall.MomentSchurGrowthTableauEquiv
import Nuttall.MomentSchurGrowthTableauWeights
import Nuttall.MomentSchurAdjacentSymmetry
import Mathlib.Data.Fintype.BigOperators
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open scoped BigOperators
open private schurTableauWeight_eq_count from Nuttall.MomentSchurAdjacentSymmetry

private theorem schurCountLetter_align {L a : ℕ} {μ ν : Fin L → ℕ} (H : μ=ν)
    (F : SchurCell ν → Fin a) (k : ℕ) :
    schurCountLetter (F ∘ schurGrowthAlignCell H) k = schurCountLetter F k := by
  subst ν
  have E : F ∘ schurGrowthAlignCell (rfl : μ=μ) = F := by
    funext c
    cases c
    rfl
  rw [E]

/-- At a matrix boundary, taking the finite prefix profile before or
after reversing the coordinate gives the same row of the growth grid. -/
private theorem schurPairedMatrix_row_profile {n m : ℕ} (w : Fin n → Fin m → ℕ)
    (i : ℕ) (hi : i≤n) :
    (schurGrowthBoundaries w).rowChain.rows i = schurGrowthGrid (schurGrowthPad w) i m := by
  change schurGrowthGrid (schurGrowthPad w) (n-(n-i)) m = _
  rw [show n-(n-i)=i by omega]

private theorem schurPairedMatrix_col_profile {n m : ℕ} (w : Fin n → Fin m → ℕ)
    (j : ℕ) (hj : j≤m) :
    (schurGrowthBoundaries w).colChain.rows j = schurGrowthGrid (schurGrowthPad w) n j := by
  change schurGrowthGrid (schurGrowthPad w) n (m-(m-j)) = _
  rw [show m-(m-j)=j by omega]

theorem schurCauchyPair_row_content {n m L : ℕ} (hn : n≤L+1)
    (w : Fin n → Fin m → ℕ) (i : Fin n) :
    schurCountLetter (schurTableauPairOfBoundaries (L+1) (schurGrowthBoundaries w)).2.1.val i.val =
      ∑ j : Fin m, w i j := by
  let B := schurGrowthBoundaries w
  have H := schurGrowthChain_step_weight (n:=L+1) B.rowChain i
  have A : (∑ k : Fin (L+1), B.rowChain.rows (i.val+1) k.val) =
      schurGrowthDegree L (schurGrowthGrid (schurGrowthPad w) (i.val+1) m) := by
    simp only [B,schurPairedMatrix_row_profile w _ i.isLt,schurGrowthDegree,Fin.sum_univ_eq_sum_range]
  have C : (∑ k : Fin (L+1), B.rowChain.rows i.val k.val) =
      schurGrowthDegree L (schurGrowthGrid (schurGrowthPad w) i.val m) := by
    simp only [B,schurPairedMatrix_row_profile w _ i.isLt.le,schurGrowthDegree,Fin.sum_univ_eq_sum_range]
  rw [A,C] at H
  have E := schurGrowthGrid_row_degree_minimal (schurGrowthPad w) L i.val m (by
    have I := i.isLt
    omega)
  change schurCountLetter (B.rowChain.tableau (n:=L+1)) i.val = _
  have W := Nat.add_left_cancel (H.symm.trans E)
  rw [W,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [schurGrowthPad,i.isLt,j.isLt]

theorem schurCauchyPair_col_content {n m L : ℕ} (hn : n≤L+1)
    (w : Fin n → Fin m → ℕ) (j : Fin m) :
    schurCountLetter (schurTableauPairOfBoundaries (L+1) (schurGrowthBoundaries w)).2.2.val j.val =
      ∑ i : Fin n, w i j := by
  let B := schurGrowthBoundaries w
  let Eshape : (fun i : Fin (L+1) => B.rowChain.rows n i.val) =
      (fun i : Fin (L+1) => B.colChain.rows m i.val) :=
    funext (fun i => (congrFun B.chain_ends i.val).symm)
  change schurCountLetter (B.colChain.tableau ∘ schurGrowthAlignCell Eshape) j.val = _
  rw [schurCountLetter_align]
  have H := schurGrowthChain_step_weight (n:=L+1) B.colChain j
  have A : (∑ k : Fin (L+1), B.colChain.rows (j.val+1) k.val) =
      schurGrowthDegree L (schurGrowthGrid (schurGrowthPad w) n (j.val+1)) := by
    simp only [B,schurPairedMatrix_col_profile w _ j.isLt,schurGrowthDegree,Fin.sum_univ_eq_sum_range]
  have C : (∑ k : Fin (L+1), B.colChain.rows j.val k.val) =
      schurGrowthDegree L (schurGrowthGrid (schurGrowthPad w) n j.val) := by
    simp only [B,schurPairedMatrix_col_profile w _ j.isLt.le,schurGrowthDegree,Fin.sum_univ_eq_sum_range]
  rw [A,C] at H
  have E := schurGrowthGrid_col_degree_minimal (schurGrowthPad w) L n j.val hn
  have W := Nat.add_left_cancel (H.symm.trans E)
  rw [W,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [schurGrowthPad,i.isLt,j.isLt]

/-- The two tableau monomials multiply to the original matrix
monomial; the shapes and the parameters do not affect the identity. -/
theorem schurCauchyPair_matrix_weight {R : Type*} [CommMonoid R] {n m L : ℕ}
    (hn : n≤L+1) (x : Fin n → R) (y : Fin m → R)
    (w : Fin n → Fin m → ℕ) :
    let P := schurGrowthTableauEquiv_rows (L:=L+1) hn w
    (∏ c, x (P.2.1.val c))*(∏ c, y (P.2.2.val c)) =
      ∏ p : Fin n × Fin m, (x p.1*y p.2) ^ w p.1 p.2 := by
  classical
  let P := schurTableauPairOfBoundaries (L+1) (schurGrowthBoundaries w)
  change (∏ c, x (P.2.1.val c))*(∏ c, y (P.2.2.val c)) = _
  rw [schurTableauWeight_eq_count,schurTableauWeight_eq_count]
  -- Use the row and column content identities before rearranging products.
  simp_rw [P,schurCauchyPair_row_content hn,
    schurCauchyPair_col_content hn]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Fintype.prod_prod_type]
  simp_rw [mul_pow,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun i j => y j ^ w i j)]

#print axioms schurCauchyPair_matrix_weight

end Nuttall
