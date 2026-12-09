import Nuttall.MomentSchurGrowthTableauEquiv
import Mathlib.Basic.Real.Basic

namespace Nuttall

/-- Only the first row is needed for the conditioning event in the
phase proof. Its local max-plus rule shows entrywise monotonicity
without an external characterization by paths. -/
theorem schurGrowthGrid_firstRow_mono {w v : ℕ → ℕ → ℕ}
    (h : ∀ i j, w i j ≤ v i j) (i j : ℕ) :
    schurGrowthGrid w i j 0 ≤ schurGrowthGrid v i j 0 := by
  cases i with
  | zero => simp [schurGrowthGrid]
  | succ i =>
    cases j with
    | zero => simp [schurGrowthGrid]
    | succ j =>
      simp only [Nat.succ_eq_add_one, schurGrowthGrid, schurGrowthUpdate]
      exact Nat.add_le_add (max_le_max
        (schurGrowthGrid_firstRow_mono h i (j+1))
        (schurGrowthGrid_firstRow_mono h (i+1) j)) (h i j)
termination_by i+j
decreasing_by all_goals omega

theorem schurGrowthPad_entrywise_mono {n m : ℕ} {w v : Fin n → Fin m → ℕ}
    (h : w ≤ v) (i j : ℕ) :
    schurGrowthPad w i j ≤ schurGrowthPad v i j := by
  unfold schurGrowthPad
  split_ifs
  · exact h _ _
  · exact le_rfl
  · exact le_rfl

theorem schurGrowthGrid_firstRow_mono_rows (w : ℕ → ℕ → ℕ) (j : ℕ) :
    Monotone (fun i => schurGrowthGrid w i j 0) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (schurGrowthGrid_v_edge w i j 0).2

theorem schurGrowthGrid_firstRow_mono_cols (w : ℕ → ℕ → ℕ) (i : ℕ) :
    Monotone (fun j => schurGrowthGrid w i j 0) := by
  apply monotone_nat_of_le_succ
  intro j
  exact (schurGrowthGrid_h_edge w i j 0).2

/-- Each cell weight is bounded by the terminal first row, so the
conditioned box is finite: the event with width r implies all entries
are at most r, including when one alphabet is empty. -/
theorem schurGrowth_weight_le_firstRow {n m : ℕ} (w : Fin n → Fin m → ℕ)
    (i : Fin n) (j : Fin m) :
    w i j ≤ schurGrowthGrid (schurGrowthPad w) n m 0 := by
  have H : w i j ≤ schurGrowthGrid (schurGrowthPad w) (i.val+1) (j.val+1) 0 := by
    simp only [schurGrowthGrid, schurGrowthUpdate, schurGrowthPad, dif_pos i.isLt,
      dif_pos j.isLt, Fin.eta]
    omega
  exact H.trans ((schurGrowthGrid_firstRow_mono_rows _ (j.val+1)
    (Nat.succ_le_of_lt i.isLt)).trans
      (schurGrowthGrid_firstRow_mono_cols _ n (Nat.succ_le_of_lt j.isLt)))

theorem schurGrowthTableauEquiv_firstRow {n m L : ℕ} (hn : n ≤ L+1)
    (w : Fin n → Fin m → ℕ) :
    (schurGrowthTableauEquiv_rows hn w).1.val 0 =
      schurGrowthGrid (schurGrowthPad w) n m 0 := by
  change schurGrowthGrid (schurGrowthPad w) (n-(n-n)) m ((0:Fin (L+1)).val) = _
  simp

/-- The indicator of fitting in the rectangle is antitone in the
entries, as required for the finite product covariance inequality. -/
theorem schurGrowth_rectangleEvent_antitone {n m L : ℕ} (hn : n ≤ L+1) (r : ℕ) :
    Antitone (fun w : Fin n → Fin m → ℕ =>
      if ∀ k, (schurGrowthTableauEquiv_rows hn w).1.val k ≤ r then (1:ℝ) else 0) := by
  classical
  intro w v hw
  have h (z : Fin n → Fin m → ℕ) :
      (∀ k, (schurGrowthTableauEquiv_rows hn z).1.val k ≤ r) ↔
      schurGrowthGrid (schurGrowthPad z) n m 0 ≤ r := by
    rw [← schurGrowthTableauEquiv_firstRow hn]
    exact ⟨fun h => h 0, fun h k =>
      ((schurGrowthTableauEquiv_rows hn z).1.property (Fin.zero_le k)).trans h⟩
  simp only [h]
  have H := schurGrowthGrid_firstRow_mono (schurGrowthPad_entrywise_mono hw) n m
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

#print axioms schurGrowthGrid_firstRow_mono
#print axioms schurGrowth_weight_le_firstRow
#print axioms schurGrowth_rectangleEvent_antitone

end Nuttall
