import Nuttall.MomentSchurGrowthGrid

namespace Nuttall

open scoped BigOperators

def schurGrowthDegree (L : ℕ) (shape : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (L+1), shape k

/-- The box count gained by the right boundary equals the matrix row sum. -/
theorem schurGrowthGrid_row_degree (weights : ℕ → ℕ → ℕ) (L i j : ℕ) (hL : i+1≤L) :
    schurGrowthDegree L (schurGrowthGrid weights (i+1) j) =
    schurGrowthDegree L (schurGrowthGrid weights i j) + ∑ v ∈ Finset.range j, weights i v := by
  induction j with
  | zero =>
    cases i <;> simp [schurGrowthGrid,schurGrowthDegree]
  | succ j ih =>
    have H := schurGrowthGrid_degree_square weights i j L (Or.inl hL)
    change schurGrowthDegree L (schurGrowthGrid weights (i+1) (j+1)) +
      schurGrowthDegree L (schurGrowthGrid weights i j) =
      schurGrowthDegree L (schurGrowthGrid weights i (j+1)) +
      schurGrowthDegree L (schurGrowthGrid weights (i+1) j) + weights i j at H
    change schurGrowthDegree L (schurGrowthGrid weights (i+1) (j+1)) =
      schurGrowthDegree L (schurGrowthGrid weights i (j+1)) +
        ∑ v ∈ Finset.range (j+1), weights i v
    rw [Finset.sum_range_succ]
    rw [ih] at H
    omega

/-- The box count gained by the bottom boundary equals the matrix column sum. -/
theorem schurGrowthGrid_col_degree (weights : ℕ → ℕ → ℕ) (L i j : ℕ) (hL : j+1≤L) :
    schurGrowthDegree L (schurGrowthGrid weights i (j+1)) =
    schurGrowthDegree L (schurGrowthGrid weights i j) + ∑ u ∈ Finset.range i, weights u j := by
  induction i with
  | zero =>
    simp [schurGrowthGrid,schurGrowthDegree]
  | succ i ih =>
    have H := schurGrowthGrid_degree_square weights i j L (Or.inr hL)
    change schurGrowthDegree L (schurGrowthGrid weights (i+1) (j+1)) +
      schurGrowthDegree L (schurGrowthGrid weights i j) =
      schurGrowthDegree L (schurGrowthGrid weights i (j+1)) +
      schurGrowthDegree L (schurGrowthGrid weights (i+1) j) + weights i j at H
    change schurGrowthDegree L (schurGrowthGrid weights (i+1) (j+1)) =
      schurGrowthDegree L (schurGrowthGrid weights (i+1) j) +
        ∑ u ∈ Finset.range (i+1), weights u j
    rw [Finset.sum_range_succ]
    rw [ih] at H
    omega

#print axioms schurGrowthGrid_row_degree
#print axioms schurGrowthGrid_col_degree

end Nuttall
