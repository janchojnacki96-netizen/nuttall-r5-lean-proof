import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- Row-wise summation over nonempty finite sets preserves strict sign
when every tuple of chosen rows has a positive determinant. -/
theorem det_rowwise_sum_pos {k : ℕ} (S : Fin k → Finset ℕ)
    (g : Fin k → ℕ → Fin k → ℝ)
    (hS : ∀ i, (S i).Nonempty)
    (hg : ∀ x : Fin k → ℕ, (∀ i, x i ∈ S i) →
      0 < (Matrix.of (fun i j => g i (x i) j)).det) :
    0 < (Matrix.of (fun i j => ∑ x ∈ S i, g i x j)).det := by
  classical
  let f : MultilinearMap ℝ (fun _ : Fin k => Fin k → ℝ) ℝ :=
    Matrix.detRowAlternating.toMultilinearMap
  have he : (Matrix.of (fun i j => ∑ x ∈ S i, g i x j)) =
      (fun i => ∑ x ∈ S i, g i x : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Finset.sum_apply]
  rw [he]
  change 0 < f (fun i => ∑ x ∈ S i, g i x)
  rw [f.map_sum_finset g S]
  apply Finset.sum_pos
  · intro x hx
    exact hg x (Fintype.mem_piFinset.mp hx)
  · let x (i : Fin k) := Classical.choose (hS i)
    exact ⟨x, Fintype.mem_piFinset.mpr (fun i => Classical.choose_spec (hS i))⟩

/-- Telescoping the first differences over disjoint consecutive intervals
turns the positivity of all ordered difference determinants into positivity
of the matrix of all adjacent differences of the selected rows. -/
theorem det_selected_row_differences_pos {k : ℕ}
    (b : ℕ → Fin k → ℝ) (u : Fin (k+1) → ℕ) (hu : StrictMono u)
    (hpos : ∀ x : Fin k → ℕ, StrictMono x → (∀ i, x i < u (Fin.last k)) →
      0 < (Matrix.of (fun i j => b (x i+1) j - b (x i) j)).det) :
    0 < (Matrix.of (fun i j => b (u i.succ) j - b (u i.castSucc) j)).det := by
  let S (i : Fin k) := Finset.Ico (u i.castSucc) (u i.succ)
  let g (_ : Fin k) (x : ℕ) (j : Fin k) := b (x+1) j - b x j
  have hs (i : Fin k) : (S i).Nonempty :=
    ⟨u i.castSucc, Finset.mem_Ico.mpr ⟨le_rfl,hu i.castSucc_lt_succ⟩⟩
  have hg (x : Fin k → ℕ) (hx : ∀ i, x i ∈ S i) :
      0 < (Matrix.of (fun i j => g i (x i) j)).det := by
    have H (i : Fin k) := Finset.mem_Ico.mp (hx i)
    apply hpos x
    · intro i j hij
      have hh : i.succ ≤ j.castSucc := by
        change i.val+1 ≤ j.val
        exact Nat.succ_le_of_lt hij
      exact (H i).2.trans_le ((hu.monotone hh).trans (H j).1)
    · intro i
      exact (H i).2.trans_le (hu.monotone (Fin.le_last _))
  have he : Matrix.of (fun i j => ∑ x ∈ S i, g i x j) =
      Matrix.of (fun i j => b (u i.succ) j - b (u i.castSucc) j) := by
    ext i j
    simp only [Matrix.of_apply, S, g]
    rw [Finset.sum_Ico_eq_sub _ (hu i.castSucc_lt_succ).le,
      Finset.sum_range_sub (fun x : ℕ => b x j) (u i.succ),
      Finset.sum_range_sub (fun x : ℕ => b x j) (u i.castSucc)]
    ring
  rw [← he]
  exact det_rowwise_sum_pos S g hs hg

#print axioms det_rowwise_sum_pos
#print axioms det_selected_row_differences_pos

end Nuttall
