import Nuttall.MomentSchurAdjacentLetterInvolution
import Nuttall.MomentSchurPairedLetterCounts
import Mathlib.Data.Finset.Sigma

namespace Nuttall

open scoped BigOperators Classical

noncomputable def schurCountCells {n : ℕ} {shape : Fin n → ℕ}
    (P : SchurCell shape → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem schurCountCells_congr {n : ℕ} {shape : Fin n → ℕ}
    {P Q : SchurCell shape → Prop} (h : ∀ p, P p ↔ Q p) :
    schurCountCells P=schurCountCells Q := by
  have E : P=Q := funext (fun p => propext (h p))
  rw [E]

private theorem schurCountCells_or {n : ℕ} {shape : Fin n → ℕ}
    {P Q : SchurCell shape → Prop} (h : ∀ p, ¬(P p ∧ Q p)) :
    schurCountCells (fun p => P p ∨ Q p)=schurCountCells P+schurCountCells Q := by
  classical
  unfold schurCountCells
  calc
    _ = (Finset.univ.filter P ∪ Finset.univ.filter Q).card := by
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    _ = _ := by
      apply Finset.card_union_of_disjoint
      refine Finset.disjoint_left.mpr ?_
      intro p hp hq
      exact h p ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hq).2⟩

private theorem schurCountCells_by_rows {n : ℕ} {shape : Fin n → ℕ}
    (P : SchurCell shape → Prop) :
    schurCountCells P =
      ∑ i : Fin n, ((Finset.univ : Finset (Fin (shape i))).filter (fun j => P ⟨i,j⟩)).card := by
  classical
  have E : (Finset.univ.filter P) =
      (Finset.univ : Finset (Fin n)).sigma
        (fun i => (Finset.univ : Finset (Fin (shape i))).filter (fun j => P ⟨i,j⟩)) := by
    ext p
    rcases p with ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sigma]
  unfold schurCountCells
  rw [E,Finset.card_sigma]

noncomputable def schurCountLetter {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) : ℕ :=
  schurCountCells (fun p => (F p).val=k)

private theorem schurCountLetter_lower_split {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountLetter F k = schurCountCells (schurHasPairedBelow F k) +
      schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k) := by
  classical
  unfold schurCountLetter
  refine (schurCountCells_congr ?_).trans (schurCountCells_or ?_)
  · intro p
    constructor
    · intro he
      by_cases h : schurHasPairedBelow F k p
      · exact Or.inl h
      · right
        refine ⟨⟨Or.inl he,h,?_⟩,he⟩
        intro H
        have hbad := H.1
        omega
    · rintro (h|h)
      · exact h.1
      · exact h.2
  · intro p h
    exact h.2.1.2.1 h.1

private theorem schurCountLetter_higher_split {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountLetter F (k+1) = schurCountCells (schurHasPairedAbove F k) +
      schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k+1) := by
  classical
  unfold schurCountLetter
  refine (schurCountCells_congr ?_).trans (schurCountCells_or ?_)
  · intro p
    constructor
    · intro he
      by_cases h : schurHasPairedAbove F k p
      · exact Or.inl h
      · right
        refine ⟨⟨Or.inr he,?_,h⟩,he⟩
        intro H
        have hbad := H.1
        omega
    · rintro (h|h)
      · exact h.1
      · exact h.2
  · intro p h
    exact h.2.1.2.2 h.1

private theorem schurCountPaired_eq {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountCells (schurHasPairedBelow F k) =
      schurCountCells (schurHasPairedAbove F k) := by
  classical
  simpa only [schurCountCells,Fintype.card_subtype] using
    Fintype.card_congr (schurPairedCellsEquiv F k)

private theorem schurCountFreeHigher_by_rows {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k+1) =
      ∑ i : Fin n, schurFreeHigherCount F k i := by
  classical
  rw [schurCountCells_by_rows]
  simp only [schurFreeHigherCount,schurFreeAdjacentRow,Finset.filter_filter, and_comm]

private theorem schurCountFreeLower_by_rows {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k) =
      ∑ i : Fin n, ((schurFreeAdjacentRow F k i).card-schurFreeHigherCount F k i) := by
  classical
  rw [schurCountCells_by_rows]
  apply Finset.sum_congr rfl
  intro i _
  let S := schurFreeAdjacentRow F k i
  have H := S.card_filter_add_card_filter_not (fun j => (F ⟨i,j⟩).val=k+1)
  change schurFreeHigherCount F k i+(S.filter _).card=S.card at H
  calc
    _ = (S.filter (fun j => ¬(F ⟨i,j⟩).val=k+1)).card := by
      apply congrArg Finset.card
      ext j
      simp only [S,schurFreeAdjacentRow,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h
        exact ⟨h.1,by rw [h.2]; omega⟩
      · intro h
        exact ⟨h.1,h.1.1.resolve_right h.2⟩
    _ = _ := by
      change _=S.card-schurFreeHigherCount F k i
      omega

theorem schurAdjacentLetterSwap_count_higher {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) :
    schurCountLetter (schurAdjacentLetterSwap F k hk) (k+1)=schurCountLetter F k := by
  rw [schurCountLetter_higher_split,schurCountLetter_lower_split,
    schurCountFreeHigher_by_rows,schurCountFreeLower_by_rows]
  rw [schurCountCells_congr (schurAdjacentLetterSwap_paired_above_iff hF hk),
    ← schurCountPaired_eq F k]
  simp only [schurAdjacentLetterSwap_higherCount hF hk]

theorem schurAdjacentLetterSwap_count_lower {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) :
    schurCountLetter (schurAdjacentLetterSwap F k hk) k=schurCountLetter F (k+1) := by
  have H := schurAdjacentLetterSwap_count_higher (schurAdjacentLetterSwap_semistandard hs hF hk) hk
  rw [schurAdjacentLetterSwap_involutive_on_filling hF hk] at H
  exact H.symm

theorem schurAdjacentLetterSwap_count_other {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} {k a : ℕ} (hk : k+1<m)
    (ha : a≠k) (ha' : a≠k+1) :
    schurCountLetter (schurAdjacentLetterSwap F k hk) a=schurCountLetter F a := by
  apply schurCountCells_congr
  intro p
  have H := schurAdjacentLetterSwap_val_cases F hk p
  omega

#print axioms schurAdjacentLetterSwap_count_higher
#print axioms schurAdjacentLetterSwap_count_lower
#print axioms schurAdjacentLetterSwap_count_other

end Nuttall
