import Nuttall.MomentSchurPhasePairFiber
import Nuttall.MomentSchurPhaseIndependentCuts
import Nuttall.MomentSchurAdjacentLetterCounts

namespace Nuttall

open scoped BigOperators Classical

private theorem phase_schurCountCells_congr {n : ℕ} {shape : Fin n → ℕ}
    {P Q : SchurCell shape → Prop} (h : ∀ p, P p ↔ Q p) :
    schurCountCells P=schurCountCells Q := by
  have E : P=Q := funext (fun p => propext (h p))
  rw [E]

private theorem phase_schurCountCells_or {n : ℕ} {shape : Fin n → ℕ}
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

private theorem phase_schurCountCells_by_rows {n : ℕ} {shape : Fin n → ℕ}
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

private theorem phase_schurCountLetter_lower_split {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountLetter F k = schurCountCells (schurHasPairedBelow F k) +
      schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k) := by
  classical
  unfold schurCountLetter
  refine (phase_schurCountCells_congr ?_).trans (phase_schurCountCells_or ?_)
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

private theorem phase_schurCountLetter_higher_split {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountLetter F (k+1) = schurCountCells (schurHasPairedAbove F k) +
      schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k+1) := by
  classical
  unfold schurCountLetter
  refine (phase_schurCountCells_congr ?_).trans (phase_schurCountCells_or ?_)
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

private theorem phase_schurCountPaired_eq {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountCells (schurHasPairedBelow F k) =
      schurCountCells (schurHasPairedAbove F k) := by
  classical
  simpa only [schurCountCells,Fintype.card_subtype] using
    Fintype.card_congr (schurPairedCellsEquiv F k)

private theorem phase_schurCountFreeHigher_by_rows {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k+1) =
      ∑ i : Fin n, schurFreeHigherCount F k i := by
  classical
  rw [phase_schurCountCells_by_rows]
  simp only [schurFreeHigherCount,schurFreeAdjacentRow,Finset.filter_filter, and_comm]

private theorem phase_schurCountFreeLower_by_rows {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    schurCountCells (fun p => schurIsFreeAdjacentLetter F k p ∧ (F p).val=k) =
      ∑ i : Fin n, ((schurFreeAdjacentRow F k i).card-schurFreeHigherCount F k i) := by
  classical
  rw [phase_schurCountCells_by_rows]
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

/-- The imbalance from the two fixed letters in each vertical
pair is zero. In a fiber parametrized by row cuts, its difference
is exactly the sum of the centered row differences. -/
theorem schurAdjacentFiber_difference_eq_cuts {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m}
    (hF : SchurSemistandard shape F) {k : ℕ} (hk : k+1<m)
    (u : ∀ i : Fin n, Fin ((schurFreeAdjacentRow F k i).card+1)) :
    let G := (schurAdjacentFiberEquivCuts hs hF hk u).val
    (schurCountLetter G k:ℝ)-(schurCountLetter G (k+1):ℝ) =
      phaseCutsTotal (fun i => (schurFreeAdjacentRow F k i).card) u := by
  let G := schurAdjacentLetterRebalance F k hk (fun i => (u i).val)
  change (schurCountLetter G k:ℝ)-(schurCountLetter G (k+1):ℝ) = _
  rw [phase_schurCountLetter_lower_split,phase_schurCountLetter_higher_split,
    phase_schurCountPaired_eq,phase_schurCountFreeLower_by_rows,phase_schurCountFreeHigher_by_rows]
  push_cast
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  unfold phaseCutsTotal
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : (schurFreeAdjacentRow G k i).card = (schurFreeAdjacentRow F k i).card :=
    congrArg Finset.card (schurAdjacentLetterRebalance_freeRow_eq hF hk _ i)
  have h₂ : schurFreeHigherCount G k i =
      (schurFreeAdjacentRow F k i).card - (u i).val :=
    schurAdjacentLetterRebalance_higherCount hF hk _ i
  have hc : (u i).val ≤ (schurFreeAdjacentRow F k i).card :=
    Nat.le_of_lt_succ (u i).isLt
  simp only [h₁,h₂,phaseCutDifference]
  have E : (schurFreeAdjacentRow F k i).card -
      ((schurFreeAdjacentRow F k i).card - (u i).val) = (u i).val := by omega
  rw [E,Nat.cast_sub hc]
  ring

/-- The total number of free cells is at most the total number of
occurrences of the two letters, including their fixed vertical pairs. -/
theorem schurAdjacent_freeCount_le_total {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :
    (∑ i, (schurFreeAdjacentRow F k i).card) ≤
      schurCountLetter F k+schurCountLetter F (k+1) := by
  rw [phase_schurCountLetter_lower_split,phase_schurCountLetter_higher_split,
    phase_schurCountFreeLower_by_rows,phase_schurCountFreeHigher_by_rows]
  have H (i : Fin n) : (schurFreeAdjacentRow F k i).card =
      ((schurFreeAdjacentRow F k i).card-schurFreeHigherCount F k i) +
        schurFreeHigherCount F k i := by
    exact (Nat.sub_add_cancel (Finset.card_filter_le ..)).symm
  conv_lhs => arg 2; ext i; rw [H]
  rw [Finset.sum_add_distrib]
  omega

#print axioms schurAdjacentFiber_difference_eq_cuts
#print axioms schurAdjacent_freeCount_le_total

end Nuttall
