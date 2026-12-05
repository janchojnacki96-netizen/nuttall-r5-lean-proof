import Nuttall.MomentSchurPhaseConditionedEquiv
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

private theorem phaseGrowthGrid_zero_firstRow (i j : ℕ) :
    schurGrowthGrid (fun _ _ => 0) i j 0 = 0 := by
  cases i with
  | zero => simp [schurGrowthGrid]
  | succ i =>
    cases j with
    | zero => simp [schurGrowthGrid]
    | succ j =>
      simp only [Nat.succ_eq_add_one,schurGrowthGrid,schurGrowthUpdate,add_zero]
      rw [phaseGrowthGrid_zero_firstRow i (j+1), phaseGrowthGrid_zero_firstRow (i+1) j]
      rfl
termination_by i+j
decreasing_by all_goals omega

theorem schurPhaseConditionedBox_zero {n m L : ℕ} (hn : n≤L+1) (r : ℕ) :
    ∀ k, (schurGrowthTableauEquiv_rows hn
      (schurPhaseBoxMatrix (fun _ : Fin n × Fin m => (0:Fin (r+1))))).1.val k≤r := by
  let w := schurPhaseBoxMatrix (fun _ : Fin n × Fin m => (0:Fin (r+1)))
  have hw : schurGrowthPad w = fun _ _ => 0 := by
    funext i j
    simp [schurGrowthPad, w, schurPhaseBoxMatrix]
  have H := schurGrowthTableauEquiv_firstRow hn w
  rw [hw,phaseGrowthGrid_zero_firstRow] at H
  intro k
  calc
    _ ≤ (schurGrowthTableauEquiv_rows hn w).1.val 0 :=
      (schurGrowthTableauEquiv_rows hn w).1.property (Fin.zero_le k)
    _ = 0 := H
    _ ≤ r := Nat.zero_le _

/-- The all-zero matrix contributes exactly one to the absolute
finite sum. This is the lower bound used before multiplying the
normalized cosine margin by that sum. -/
theorem schurPhaseConditionedBox_absolute_total_ge_one {n m L : ℕ} (hn : n≤L+1)
    (r : ℕ) (q : Fin n × Fin m → ℝ) (hq : ∀ p, 0≤q p) :
    (1:ℝ) ≤ ∑ u : SchurPhaseConditionedBox (m:=m) hn r, ∏ p, q p ^ ((u.val p).val) := by
  classical
  let z : SchurPhaseConditionedBox (m:=m) hn r :=
    ⟨fun _ => 0, schurPhaseConditionedBox_zero hn r⟩
  have H : (∏ p, q p ^ ((z.val p).val)) = 1 := by simp [z]
  rw [← H]
  exact Finset.single_le_sum
    (f:=fun u : SchurPhaseConditionedBox (m:=m) hn r => ∏ p, q p ^ ((u.val p).val))
    (fun u _ => Finset.prod_nonneg (fun p _ => pow_nonneg (hq p) ((u.val p).val)))
    (Finset.mem_univ z)

#print axioms schurPhaseConditionedBox_absolute_total_ge_one

end Nuttall
