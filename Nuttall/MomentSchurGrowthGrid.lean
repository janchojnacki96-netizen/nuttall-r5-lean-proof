import Nuttall.MomentSchurGrowthLocalRule

namespace Nuttall

open scoped BigOperators

/-- Fill the growth diagram from its empty top and left boundaries.
Both directions use the same local update, so the two output
boundaries are horizontal-strip chains. -/
def schurGrowthGrid (weights : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _ => fun _ => 0
  | _+1, 0 => fun _ => 0
  | i+1, j+1 => schurGrowthUpdate (schurGrowthGrid weights i j)
      (schurGrowthGrid weights i (j+1)) (schurGrowthGrid weights (i+1) j) (weights i j)
termination_by i j => i+j

theorem schurGrowthGrid_edges (weights : ℕ → ℕ → ℕ) (i j : ℕ) :
    schurGrowthInterlaces (schurGrowthGrid weights (i-1) j) (schurGrowthGrid weights i j) ∧
    schurGrowthInterlaces (schurGrowthGrid weights i (j-1)) (schurGrowthGrid weights i j) := by
  cases i with
  | zero =>
    simp [schurGrowthGrid,schurGrowthInterlaces]
  | succ i =>
    cases j with
    | zero =>
      cases i <;> simp [schurGrowthGrid,schurGrowthInterlaces]
    | succ j =>
      have hne := (schurGrowthGrid_edges weights i (j+1)).2
      have hsw := (schurGrowthGrid_edges weights (i+1) j).1
      simp only [Nat.add_sub_cancel] at hne hsw
      have H := schurGrowthUpdate_interlaces (weights i j) hne hsw
      simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,schurGrowthGrid] using H
termination_by i+j
decreasing_by all_goals omega

theorem schurGrowthGrid_v_edge (weights : ℕ → ℕ → ℕ) (i j : ℕ) :
    schurGrowthInterlaces (schurGrowthGrid weights i j) (schurGrowthGrid weights (i+1) j) := by
  simpa only [Nat.add_sub_cancel] using (schurGrowthGrid_edges weights (i+1) j).1

theorem schurGrowthGrid_h_edge (weights : ℕ → ℕ → ℕ) (i j : ℕ) :
    schurGrowthInterlaces (schurGrowthGrid weights i j) (schurGrowthGrid weights i (j+1)) := by
  simpa only [Nat.add_sub_cancel] using (schurGrowthGrid_edges weights i (j+1)).2

theorem schurGrowthGrid_support_v (weights : ℕ → ℕ → ℕ) (i j k : ℕ) (h : i≤k) :
    schurGrowthGrid weights i j k = 0 := by
  induction i generalizing k with
  | zero => simp [schurGrowthGrid]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have H := (schurGrowthGrid_v_edge weights i j k).1
      rw [ih k (by omega)] at H
      exact Nat.eq_zero_of_le_zero H

theorem schurGrowthGrid_support_h (weights : ℕ → ℕ → ℕ) (i j k : ℕ) (h : j≤k) :
    schurGrowthGrid weights i j k = 0 := by
  induction j generalizing k with
  | zero => cases i <;> simp [schurGrowthGrid]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have H := (schurGrowthGrid_h_edge weights i j k).1
      rw [ih k (by omega)] at H
      exact Nat.eq_zero_of_le_zero H

theorem schurGrowthGrid_antitone (weights : ℕ → ℕ → ℕ) (i j : ℕ) :
    Antitone (schurGrowthGrid weights i j) := by
  apply antitone_nat_of_succ_le
  intro k
  rcases i with _|i
  · simp [schurGrowthGrid]
  · have H := schurGrowthGrid_v_edge weights i j k
    exact H.1.trans H.2

/-- Each square changes the two boundary increments by its label.
This finite degree statement is the weight preservation step in
the matrix-to-tableaux correspondence. -/
theorem schurGrowthGrid_degree_square (weights : ℕ → ℕ → ℕ) (i j L : ℕ)
    (hL : (i+1≤L) ∨ (j+1≤L)) :
    (∑ k ∈ Finset.range (L+1), schurGrowthGrid weights (i+1) (j+1) k) +
      (∑ k ∈ Finset.range (L+1), schurGrowthGrid weights i j k) =
    (∑ k ∈ Finset.range (L+1), schurGrowthGrid weights i (j+1) k) +
      (∑ k ∈ Finset.range (L+1), schurGrowthGrid weights (i+1) j k) + weights i j := by
  have H := schurGrowthUpdate_sum (weights i j)
    (schurGrowthGrid_h_edge weights i j) (schurGrowthGrid_v_edge weights i j) L
  have hcarry : min (schurGrowthGrid weights i (j+1) L)
      (schurGrowthGrid weights (i+1) j L) - schurGrowthGrid weights i j L = 0 := by
    rcases hL with hi|hj
    · simp [schurGrowthGrid_support_v weights (i+1) j L hi]
    · simp [schurGrowthGrid_support_h weights i (j+1) L hj]
  rw [hcarry,add_zero] at H
  simpa only [schurGrowthGrid] using H

#print axioms schurGrowthGrid_edges
#print axioms schurGrowthGrid_antitone
#print axioms schurGrowthGrid_degree_square

end Nuttall
