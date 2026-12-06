import Nuttall.MomentSchurGrowthWeights
import Nuttall.MomentSchurGrowthReadTableau
import Nuttall.MomentSchurAdjacentLetterCounts
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open scoped BigOperators
open private schurCountCells_by_rows from Nuttall.MomentSchurAdjacentLetterCounts

/-- Upon appending a horizontal strip the degree increases by exactly
the number of copies of its letter in the arrival tableau. -/
theorem schurGrowthChain_step_weight {m n : ℕ} (H : SchurGrowthChain m)
    (t : Fin m) :
    (∑ i : Fin n, H.rows (t.val+1) i.val) =
      (∑ i : Fin n, H.rows t.val i.val) + schurCountLetter (H.tableau (n:=n)) t.val := by
  classical
  rw [schurCountLetter,schurCountCells_by_rows,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← schurGrowthTableau_prefix_card H i t.isLt,
    ← schurGrowthTableau_prefix_card H i t.isLt.le]
  simp only [Nat.succ_eq_add_one]
  rw [schurTableauRowPrefix_card_succ]
  congr 1
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]

def schurGrowthRowChain (w : ℕ → ℕ → ℕ) (n m : ℕ) : SchurGrowthChain n where
  rows := fun i => schurGrowthGrid w i m
  start := by simp [schurGrowthGrid]
  strips := fun i => schurGrowthGrid_v_edge w i m
  antitoneRow := fun i => schurGrowthGrid_antitone w i m

def schurGrowthColChain (w : ℕ → ℕ → ℕ) (n m : ℕ) : SchurGrowthChain m where
  rows := fun j => schurGrowthGrid w n j
  start := by cases n <;> simp [schurGrowthGrid]
  strips := fun j => schurGrowthGrid_h_edge w n j
  antitoneRow := fun j => schurGrowthGrid_antitone w n j

/-- Matrix row sums are the multiplicities of letters in the
right-boundary tableau. Both tableaux have final shape G(n,m). -/
theorem schurGrowthRowChain_content (w : ℕ → ℕ → ℕ) (n m L : ℕ) (hL : n≤L)
    (i : Fin n) :
    schurCountLetter ((schurGrowthRowChain w n m).tableau (n:=L+1)) i.val =
      ∑ j ∈ Finset.range m, w i.val j := by
  have H := schurGrowthChain_step_weight (n:=L+1) (schurGrowthRowChain w n m) i
  have E := schurGrowthGrid_row_degree w L i.val m (i.isLt.trans_le hL)
  unfold schurGrowthDegree at E
  simp only [schurGrowthRowChain,Fin.sum_univ_eq_sum_range] at H
  exact Nat.add_left_cancel (H.symm.trans E)

theorem schurGrowthColChain_content (w : ℕ → ℕ → ℕ) (n m L : ℕ) (hL : m≤L)
    (j : Fin m) :
    schurCountLetter ((schurGrowthColChain w n m).tableau (n:=L+1)) j.val =
      ∑ i ∈ Finset.range n, w i j.val := by
  have H := schurGrowthChain_step_weight (n:=L+1) (schurGrowthColChain w n m) j
  have E := schurGrowthGrid_col_degree w L n j.val (j.isLt.trans_le hL)
  unfold schurGrowthDegree at E
  simp only [schurGrowthColChain,Fin.sum_univ_eq_sum_range] at H
  exact Nat.add_left_cancel (H.symm.trans E)

#print axioms schurGrowthChain_step_weight
#print axioms schurGrowthRowChain_content
#print axioms schurGrowthColChain_content

end Nuttall
