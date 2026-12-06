import Nuttall.MomentSchurGrowthWeights
import Nuttall.MomentSchurGrowthBoundaryTableau

namespace Nuttall

open scoped BigOperators

/-- Both output shapes are bounded in height by the number of
rows of the matrix, regardless of the number of columns. -/
theorem SchurPairedBoundaries.colChain_support_rows {n m : ℕ} (B : SchurPairedBoundaries n m)
    {k : ℕ} (hk : n≤k) (t : ℕ) :
    B.colChain.rows t k=0 := by
  have E := schurGrowthBoundaries_readEntries B
  rw [← E]
  change schurGrowthGrid (schurGrowthPad (schurGrowthReadEntries B)) n (m-(m-t)) k=0
  exact schurGrowthGrid_support_v _ _ _ _ hk

/-- For the degree calculation the carry vanishes already at row i
(the number of rows of the northwest and northeast corners). -/
theorem schurGrowthGrid_degree_square_minimal (weights : ℕ → ℕ → ℕ) (i j L : ℕ)
    (hL : i≤L) :
    schurGrowthDegree L (schurGrowthGrid weights (i+1) (j+1)) +
      schurGrowthDegree L (schurGrowthGrid weights i j) =
    schurGrowthDegree L (schurGrowthGrid weights i (j+1)) +
      schurGrowthDegree L (schurGrowthGrid weights (i+1) j) + weights i j := by
  have H := schurGrowthUpdate_sum (weights i j)
    (schurGrowthGrid_h_edge weights i j) (schurGrowthGrid_v_edge weights i j) L
  have hcarry : min (schurGrowthGrid weights i (j+1) L)
      (schurGrowthGrid weights (i+1) j L) - schurGrowthGrid weights i j L = 0 := by
    simp [schurGrowthGrid_support_v weights i (j+1) L hL]
  rw [hcarry,add_zero] at H
  simpa only [schurGrowthDegree,schurGrowthGrid] using H

theorem schurGrowthGrid_row_degree_minimal (weights : ℕ → ℕ → ℕ) (L i j : ℕ)
    (hL : i≤L) :
    schurGrowthDegree L (schurGrowthGrid weights (i+1) j) =
    schurGrowthDegree L (schurGrowthGrid weights i j) + ∑ v ∈ Finset.range j, weights i v := by
  induction j with
  | zero =>
    cases i <;> simp [schurGrowthGrid,schurGrowthDegree]
  | succ j ih =>
    have H := schurGrowthGrid_degree_square_minimal weights i j L hL
    rw [ih] at H
    rw [Finset.sum_range_succ]
    omega

theorem schurGrowthGrid_col_degree_minimal (weights : ℕ → ℕ → ℕ) (L i j : ℕ)
    (hL : i≤L+1) :
    schurGrowthDegree L (schurGrowthGrid weights i (j+1)) =
    schurGrowthDegree L (schurGrowthGrid weights i j) + ∑ u ∈ Finset.range i, weights u j := by
  induction i with
  | zero => simp [schurGrowthGrid,schurGrowthDegree]
  | succ i ih =>
    have H := schurGrowthGrid_degree_square_minimal weights i j L (by omega)
    rw [ih (by omega)] at H
    rw [Finset.sum_range_succ]
    omega

#print axioms SchurPairedBoundaries.colChain_support_rows
#print axioms schurGrowthGrid_row_degree_minimal
#print axioms schurGrowthGrid_col_degree_minimal

end Nuttall
