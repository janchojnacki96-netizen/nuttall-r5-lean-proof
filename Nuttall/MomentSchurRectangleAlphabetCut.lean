import Nuttall.MomentSchurRectangleRotation
import Mathlib.Order.Interval.Finset.Fin

namespace Nuttall

/-- A semistandard filling of the entire rectangle, in row/column form. -/
def SchurRectangleSemistandard {n r m : ℕ} (F : Fin n → Fin r → Fin m) : Prop :=
  (∀ i, Monotone (F i)) ∧ (∀ j, StrictMono (fun i => F i j))

/-- The part using the first `a` letters of an ordered alphabet. -/
def schurRectangleCutRow {n r m : ℕ} (F : Fin n → Fin r → Fin m)
    (a : ℕ) (i : Fin n) : Finset (Fin r) :=
  Finset.univ.filter (fun j => (F i j).val<a)

def schurRectangleCutShape {n r m : ℕ} (F : Fin n → Fin r → Fin m)
    (a : ℕ) (i : Fin n) : ℕ :=
  (schurRectangleCutRow F a i).card

theorem schurRectangleCutShape_le_width {n r m : ℕ} (F : Fin n → Fin r → Fin m)
    (a : ℕ) (i : Fin n) : schurRectangleCutShape F a i≤r := by
  simpa only [schurRectangleCutShape,Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (schurRectangleCutRow F a i))

/-- In a weakly increasing row, the first-alphabet cells occupy
exactly its initial segment of the indicated length. -/
theorem schurRectangleCutShape_mem_iff {n r m : ℕ} {F : Fin n → Fin r → Fin m}
    (hF : SchurRectangleSemistandard F) (a : ℕ) (i : Fin n) (j : Fin r) :
    (F i j).val<a ↔ j.val < schurRectangleCutShape F a i := by
  constructor
  · intro hj
    have H : Finset.Iic j ⊆ schurRectangleCutRow F a i := by
      intro k hk
      have h := hF.1 i (Finset.mem_Iic.mp hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt h hj⟩
    have Q := Finset.card_le_card H
    rw [Fin.card_Iic] at Q
    exact Nat.lt_of_succ_le Q
  · intro hj
    by_contra! h
    have H : schurRectangleCutRow F a i ⊆ Finset.Iio j := by
      intro k hk
      refine Finset.mem_Iio.mpr (lt_of_not_ge ?_)
      intro hkj
      have h' := hF.1 i hkj
      have hka := (Finset.mem_filter.mp hk).2
      exact (not_lt_of_ge h) (lt_of_le_of_lt h' hka)
    have Q := Finset.card_le_card H
    rw [Fin.card_Iio] at Q
    exact (not_lt_of_ge Q) hj

/-- Strict increase down columns forces the left alphabet to define
a partition, rather than merely an arbitrary list of row lengths. -/
theorem schurRectangleCutShape_antitone {n r m : ℕ} {F : Fin n → Fin r → Fin m}
    (hF : SchurRectangleSemistandard F) (a : ℕ) :
    Antitone (schurRectangleCutShape F a) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  have H := (hF.2 k).monotone hij
  have ha := (Finset.mem_filter.mp hk).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt H ha⟩

#print axioms schurRectangleCutShape_mem_iff
#print axioms schurRectangleCutShape_antitone

end Nuttall
