import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

namespace Nuttall

open scoped BigOperators

private theorem schur_growth_max_add_min (a b : ℕ) : max a b + min a b = a+b := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left h,Nat.add_comm]
  · rw [max_eq_left h,min_eq_right h]

/-- Horizontal-strip interlacing of successive shapes. Writing it
pointwise avoids choosing a representation of trailing zero rows. -/
def schurGrowthInterlaces (small large : ℕ → ℕ) : Prop :=
  ∀ i, large (i+1) ≤ small i ∧ small i ≤ large i

/-- The row of the outgoing partition equals the larger adjacent
row plus the incoming carry. At the top the carry is the matrix entry;
at later rows it is the excess of the smaller adjacent previous row. -/
def schurGrowthUpdate (nw ne sw : ℕ → ℕ) (entry : ℕ) : ℕ → ℕ
  | 0 => max (ne 0) (sw 0) + entry
  | i+1 => max (ne (i+1)) (sw (i+1)) + (min (ne i) (sw i)-nw i)

def schurGrowthUndo (ne sw se : ℕ → ℕ) : ℕ → ℕ :=
  fun i => min (ne i) (sw i) - (se (i+1)-max (ne (i+1)) (sw (i+1)))

def schurGrowthEntry (ne sw se : ℕ → ℕ) : ℕ :=
  se 0-max (ne 0) (sw 0)

theorem schurGrowthUpdate_interlaces {nw ne sw : ℕ → ℕ} (entry : ℕ)
    (hne : schurGrowthInterlaces nw ne) (hsw : schurGrowthInterlaces nw sw) :
    schurGrowthInterlaces ne (schurGrowthUpdate nw ne sw entry) ∧
    schurGrowthInterlaces sw (schurGrowthUpdate nw ne sw entry) := by
  have E (i : ℕ) : max (ne i) (sw i) ≤ schurGrowthUpdate nw ne sw entry i := by
    cases i <;> simp only [schurGrowthUpdate] <;> omega
  have H (i : ℕ) : schurGrowthUpdate nw ne sw entry (i+1) ≤ min (ne i) (sw i) := by
    simp only [schurGrowthUpdate]
    have h₁ := max_le (hne i).1 (hsw i).1
    have h₂ := le_min (hne i).2 (hsw i).2
    omega
  exact ⟨fun i => ⟨(H i).trans (min_le_left _ _), (le_max_left _ _).trans (E i)⟩,
    fun i => ⟨(H i).trans (min_le_right _ _), (le_max_right _ _).trans (E i)⟩⟩

theorem schurGrowthUndo_interlaces {ne sw se : ℕ → ℕ}
    (hne : schurGrowthInterlaces ne se) (hsw : schurGrowthInterlaces sw se) :
    schurGrowthInterlaces (schurGrowthUndo ne sw se) ne ∧
    schurGrowthInterlaces (schurGrowthUndo ne sw se) sw := by
  have H (i : ℕ) : max (ne (i+1)) (sw (i+1)) ≤ schurGrowthUndo ne sw se i ∧
      schurGrowthUndo ne sw se i ≤ min (ne i) (sw i) := by
    unfold schurGrowthUndo
    have h₁ := max_le (hne (i+1)).2 (hsw (i+1)).2
    have h₂ := le_min (hne i).1 (hsw i).1
    omega
  exact ⟨fun i => ⟨(le_max_left _ _).trans (H i).1, (H i).2.trans (min_le_left _ _)⟩,
    fun i => ⟨(le_max_right _ _).trans (H i).1, (H i).2.trans (min_le_right _ _)⟩⟩

theorem schurGrowthUndo_update {nw ne sw : ℕ → ℕ} (entry : ℕ)
    (hne : schurGrowthInterlaces nw ne) (hsw : schurGrowthInterlaces nw sw) :
    schurGrowthUndo ne sw (schurGrowthUpdate nw ne sw entry)=nw ∧
      schurGrowthEntry ne sw (schurGrowthUpdate nw ne sw entry)=entry := by
  constructor
  · funext i
    dsimp only [schurGrowthUndo,schurGrowthUpdate]
    have H := le_min (hne i).2 (hsw i).2
    omega
  · simp [schurGrowthEntry,schurGrowthUpdate]

theorem schurGrowthUpdate_undo {ne sw se : ℕ → ℕ}
    (hne : schurGrowthInterlaces ne se) (hsw : schurGrowthInterlaces sw se) :
    schurGrowthUpdate (schurGrowthUndo ne sw se) ne sw (schurGrowthEntry ne sw se)=se := by
  funext i
  cases i with
  | zero =>
    dsimp only [schurGrowthUpdate,schurGrowthEntry]
    have H := max_le (hne 0).2 (hsw 0).2
    omega
  | succ i =>
    have H₁ : max (ne (i+1)) (sw (i+1)) ≤ se (i+1) :=
      max_le (hne (i+1)).2 (hsw (i+1)).2
    have H₂ : se (i+1) ≤ min (ne i) (sw i) := le_min (hne i).1 (hsw i).1
    dsimp only [schurGrowthUpdate,schurGrowthUndo]
    change max (ne (i+1)) (sw (i+1)) +
      (min (ne i) (sw i) - (min (ne i) (sw i) -
        (se (i+1) - max (ne (i+1)) (sw (i+1))))) = se (i+1)
    omega

/-- A local conservation law: the sum of the two opposite corner
degrees differs by the cell label, except for the carry out of the
last retained row. The carry vanishes when the rows past the boundary
are zero. -/
theorem schurGrowthUpdate_sum {nw ne sw : ℕ → ℕ} (entry : ℕ)
    (hne : schurGrowthInterlaces nw ne) (hsw : schurGrowthInterlaces nw sw) (L : ℕ) :
    (∑ i ∈ Finset.range (L+1), schurGrowthUpdate nw ne sw entry i) +
      (∑ i ∈ Finset.range (L+1), nw i) + (min (ne L) (sw L)-nw L) =
    (∑ i ∈ Finset.range (L+1), ne i) + (∑ i ∈ Finset.range (L+1), sw i) + entry := by
  induction L with
  | zero =>
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,schurGrowthUpdate]
    have H := le_min (hne 0).2 (hsw 0).2
    have J := schur_growth_max_add_min (ne 0) (sw 0)
    omega
  | succ L ih =>
    simp only [Nat.succ_eq_add_one,Finset.sum_range_succ _ (L+1)] at *
    have H := le_min (hne (L+1)).2 (hsw (L+1)).2
    have J := schur_growth_max_add_min (ne (L+1)) (sw (L+1))
    have U := show schurGrowthUpdate nw ne sw entry (L+1) =
      max (ne (L+1)) (sw (L+1)) + (min (ne L) (sw L)-nw L) from rfl
    omega

#print axioms schurGrowthUpdate_interlaces
#print axioms schurGrowthUndo_interlaces
#print axioms schurGrowthUndo_update
#print axioms schurGrowthUpdate_undo
#print axioms schurGrowthUpdate_sum

end Nuttall
