import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

/-- An ordinate in the nontrivial strip and the corresponding radius
differ by at most one. This is purely geometric. -/
theorem centeredRadius_sandwich {δ γ : ℝ} (hδ : |δ|≤1/2) (hγ : 0≤γ) :
    γ ≤ Real.sqrt (δ^2+γ^2) ∧ Real.sqrt (δ^2+γ^2) ≤ γ+1 := by
  have h0 : 0≤δ^2+γ^2 := by positivity
  have h3 : δ^2≤1/4 := by
    have H := pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    rw [sq_abs] at H
    norm_num at H ⊢
    exact H
  constructor
  · exact (Real.le_sqrt hγ h0).2 (by linarith only [sq_nonneg δ])
  · have H : δ^2+γ^2 ≤ (γ+1)^2 := by nlinarith only [h3,hγ]
    exact (Real.sqrt_le_left (by positivity)).2 H

/-- In a finite list of zeros (with multiplicity represented by the
index), changing from height to radius only alters counts in the unit
annulus adjacent to a cutoff. -/
theorem radius_count_sandwich {ι : Type*} (Z : Finset ι) (γ R : ι → ℝ)
    (h : ∀ i∈Z, γ i≤R i ∧ R i≤γ i+1) (V : ℝ) :
    (Z.filter fun i => γ i≤V-1).card ≤ (Z.filter fun i => R i≤V).card ∧
      (Z.filter fun i => R i≤V).card ≤ (Z.filter fun i => γ i≤V).card := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hV⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,by linarith only [(h i hi).2,hV]⟩
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hV⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,(h i hi).1.trans hV⟩

/-- Simple critical-line zeros have distinct ordinates, so each supplies
a distinct radius even if off-line zeros at that same radius exist. -/
theorem card_simpleLine_le_card_radii {ι : Type*} [DecidableEq ι]
    (Z S : Finset ι) (hS : S ⊆ Z) (γ R : ι → ℝ)
    (hline : ∀ i∈S, R i=γ i)
    (hγ : Set.InjOn γ (↑S : Set ι)) : S.card ≤ (Z.image R).card := by
  have hi : Set.InjOn R (↑S : Set ι) := by
    intro i hi j hj h
    apply hγ hi hj
    simpa only [hline i hi,hline j hj] using h
  calc
    _ = (S.image R).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_image hS)

/-- For an increasing list with repetitions, the count of distinct radii
equals one plus the count of strict adjacent gaps. The final incomplete
group contributes the one and is not incorrectly counted as a gap. -/
theorem card_distinct_radius_prefix (R : ℕ → ℝ) (hR : Monotone R) (K : ℕ) :
    ((Finset.range (K+1)).image R).card =
      1+((Finset.range K).filter fun n => R n<R (n+1)).card := by
  induction K with
  | zero => simp
  | succ k ih =>
    change ((Finset.range (k+1+1)).image R).card =
      1+((Finset.range (k+1)).filter fun n => R n<R (n+1)).card
    rw [Finset.range_add_one (n:=k+1),Finset.image_insert]
    by_cases h : R k<R (k+1)
    · have hnot : R (k+1) ∉ (Finset.range (k+1)).image R := by
        intro H
        obtain ⟨i,hi,he⟩ := Finset.mem_image.mp H
        have hik : i≤k := by have H' := Finset.mem_range.mp hi; omega
        exact (not_lt_of_ge (he.symm.le.trans (hR hik))) h
      have hk : k ∉ (Finset.range k).filter (fun n => R n<R (n+1)) := by simp
      rw [Finset.card_insert_of_notMem hnot,ih,Finset.range_add_one (n:=k),
        Finset.filter_insert,if_pos h,Finset.card_insert_of_notMem hk] <;> omega
    · have hEq : R (k+1)=R k := le_antisymm (le_of_not_gt h) (hR (by omega))
      have hmem : R (k+1) ∈ (Finset.range (k+1)).image R := by
        rw [hEq]
        exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
      rw [Finset.insert_eq_of_mem hmem,ih,Finset.range_add_one (n:=k),Finset.filter_insert,if_neg h]

#print axioms centeredRadius_sandwich
#print axioms radius_count_sandwich
#print axioms card_simpleLine_le_card_radii
#print axioms card_distinct_radius_prefix

end Nuttall
