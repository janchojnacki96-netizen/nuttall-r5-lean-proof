import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace Nuttall

open scoped BigOperators

/-- A path chooses the time steps at which it moves up by one. At
other times it stays at the same height. -/
def schurPathPrefix {m : ℕ} (S : Finset (Fin m)) (t : ℕ) : Finset (Fin m) :=
  S.filter (fun i => i.val<t)

def schurPathHeight {m : ℕ} (u : ℕ) (S : Finset (Fin m)) (t : ℕ) : ℕ :=
  u+(schurPathPrefix S t).card

@[simp] theorem schurPathHeight_zero {m : ℕ} (u : ℕ) (S : Finset (Fin m)) :
    schurPathHeight u S 0=u := by
  simp [schurPathHeight,schurPathPrefix]

@[simp] theorem schurPathHeight_end {m : ℕ} (u : ℕ) (S : Finset (Fin m)) :
    schurPathHeight u S m=u+S.card := by
  unfold schurPathHeight schurPathPrefix
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]

theorem schurPathHeight_mono {m : ℕ} (u : ℕ) (S : Finset (Fin m)) :
    Monotone (schurPathHeight u S) := by
  intro t t' h
  apply Nat.add_le_add_left
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
    lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h⟩

/-- The rise in a single step is bounded by one, including times
beyond the end of the alphabet. -/
theorem schurPathHeight_succ_le {m : ℕ} (u : ℕ) (S : Finset (Fin m)) (t : ℕ) :
    schurPathHeight u S (t+1)≤schurPathHeight u S t+1 := by
  classical
  by_cases ht : t<m
  · let i : Fin m := ⟨t,ht⟩
    have H : schurPathPrefix S (t+1) ⊆ insert i (schurPathPrefix S t) := by
      intro j hj
      obtain ⟨hS,hjT⟩ := Finset.mem_filter.mp hj
      by_cases h : j.val<t
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS,h⟩)
      · have E : j=i := Fin.ext (by dsimp [i]; omega)
        exact Finset.mem_insert.mpr (Or.inl E)
    have J := (Finset.card_le_card H).trans (Finset.card_insert_le i _)
    unfold schurPathHeight
    omega
  · have H : schurPathPrefix S (t+1) ⊆ schurPathPrefix S t := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).1
      have Hj := j.isLt
      exact Finset.mem_filter.mpr ⟨hj',by omega⟩
    have J := Finset.card_le_card H
    unfold schurPathHeight
    omega

/-- Two paths whose starting heights are strictly ordered stay
strictly ordered until the first collision. There is no crossing
without a collision, since each step rises by at most one. -/
theorem schurPathHeight_lt_of_no_collision {m : ℕ} {u v : ℕ} (huv : u<v)
    (S T : Finset (Fin m)) {t : ℕ}
    (hno : ∀ a≤t, schurPathHeight u S a≠schurPathHeight v T a) :
    schurPathHeight u S t<schurPathHeight v T t := by
  induction t with
  | zero => simpa only [schurPathHeight_zero] using huv
  | succ t ih =>
    have H := ih (fun a ha => hno a (ha.trans (Nat.le_succ t)))
    have H₁ := schurPathHeight_succ_le u S t
    have H₂ : schurPathHeight v T t ≤ schurPathHeight v T (t+1) :=
      schurPathHeight_mono v T (Nat.le_succ t)
    change schurPathHeight u S (t+1) < schurPathHeight v T (t+1)
    apply lt_of_le_of_ne _ (hno (t+1) le_rfl)
    omega

/-- Weight of a path is the product of the variables at its up steps. -/
def schurPathWeight {R : Type*} [CommMonoid R] {m : ℕ}
    (x : Fin m → R) (S : Finset (Fin m)) : R :=
  ∏ i ∈ S, x i

#print axioms schurPathHeight_lt_of_no_collision

end Nuttall
