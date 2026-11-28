import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.SignVariations

namespace Nuttall

open SignType

/-- Each adjacent pair contributes one change when its product is negative. -/
theorem signVariations_eq_length_sub_one_of_alternating (xs : List ℝ)
    (h : xs.IsChain (fun x y => x*y < 0)) :
    xs.signVariations = xs.length-1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨hxy, ht⟩ := List.isChain_cons_cons.mp h
      have hx : x ≠ 0 := by
        intro e
        simp [e] at hxy
      have hy : y ≠ 0 := by
        intro e
        simp [e] at hxy
      have hne : sign x ≠ sign y := by
        intro he
        have hp := sign_eq_neg_one_iff.2 hxy
        rw [sign_mul, he] at hp
        have hsq (s : SignType) : s*s ≠ -1 := by cases s <;> decide
        exact hsq (sign y) hp
      rw [List.signVariations_cons_cons_of_ne_zero _ hx hy, ite_eq_right hne, ih ht]
      simp

/-- Joining two samples of nonzero values preserves the changes already
present within each sample. The join may contribute one more change. -/
theorem signVariations_add_le_append (xs ys : List ℝ)
    (hx : ∀ u ∈ xs, u ≠ 0) (hy : ∀ u ∈ ys, u ≠ 0) :
    xs.signVariations + ys.signVariations ≤ (xs++ys).signVariations := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx₀ := hx x (List.mem_cons_self ..)
    cases xs with
    | nil =>
      cases ys with
      | nil => simp
      | cons y ys =>
        have hy₀ := hy y (List.mem_cons_self ..)
        simp only [List.singleton_append, List.signVariations_singleton, zero_add]
        rw [List.signVariations_cons_cons_of_ne_zero _ hx₀ hy₀]
        omega
    | cons y zs =>
      have hy₀ := hx y (by simp)
      have hb := ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))
      simp only [List.cons_append] at hb ⊢
      rw [List.signVariations_cons_cons_of_ne_zero _ hx₀ hy₀,
        List.signVariations_cons_cons_of_ne_zero _ hx₀ hy₀]
      omega

#print axioms signVariations_eq_length_sub_one_of_alternating
#print axioms signVariations_add_le_append

end Nuttall
