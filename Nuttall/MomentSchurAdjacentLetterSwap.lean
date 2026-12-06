import Nuttall.MomentSchurPairedLetters

namespace Nuttall

open scoped BigOperators

/-- A k/k+1 entry not protected by an adjacent vertical pair. -/
def schurIsFreeAdjacentLetter {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (p : SchurCell shape) : Prop :=
  ((F p).val=k ∨ (F p).val=k+1) ∧
    ¬schurHasPairedBelow F k p ∧ ¬schurHasPairedAbove F k p

noncomputable def schurFreeAdjacentRow {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (i : Fin n) : Finset (Fin (shape i)) := by
  classical
  exact Finset.univ.filter (fun j => schurIsFreeAdjacentLetter F k ⟨i,j⟩)

noncomputable def schurFreeHigherCount {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (i : Fin n) : ℕ :=
  ((schurFreeAdjacentRow F k i).filter (fun j => (F ⟨i,j⟩).val=k+1)).card

noncomputable def schurFreeEarlierCount {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (p : SchurCell shape) : ℕ :=
  ((schurFreeAdjacentRow F k p.1).filter (fun j => j<p.2)).card

/-- Bender–Knuth relabeling on one adjacent pair of letters:
preserve all fixed entries and place the lower letter first in the
free slots, with the old multiplicity of the higher letter. -/
noncomputable def schurAdjacentLetterSwap {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (hk : k+1<m)
    (p : SchurCell shape) : Fin m := by
  classical
  exact if schurIsFreeAdjacentLetter F k p then
    if schurFreeEarlierCount F k p<schurFreeHigherCount F k p.1 then
      ⟨k,by omega⟩
    else ⟨k+1,hk⟩
  else F p

theorem schurAdjacentLetterSwap_eq_of_fixed {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) {k : ℕ} (hk : k+1<m)
    {p : SchurCell shape} (h : ¬schurIsFreeAdjacentLetter F k p) :
    schurAdjacentLetterSwap F k hk p = F p := by
  simp [schurAdjacentLetterSwap,h]

/-- Every originally paired column stays fixed at both positions. -/
theorem schurAdjacentLetterSwap_preserves_vertical_pair {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) {k : ℕ} (hk : k+1<m)
    {p q : SchurCell shape} (hr : q.1.val=p.1.val+1)
    (hc : q.2.val=p.2.val) (hp : (F p).val=k) (hq : (F q).val=k+1) :
    schurAdjacentLetterSwap F k hk p=F p ∧ schurAdjacentLetterSwap F k hk q=F q := by
  have P : schurHasPairedBelow F k p := ⟨hp,q,hr,hc,hq⟩
  have Q : schurHasPairedAbove F k q := ⟨hq,p,hr,hc.symm,hp⟩
  exact ⟨schurAdjacentLetterSwap_eq_of_fixed F hk (fun h => h.2.1 P),
    schurAdjacentLetterSwap_eq_of_fixed F hk (fun h => h.2.2 Q)⟩

/-- The transformation either fixes a value or stays within the
two-letter interval. -/
theorem schurAdjacentLetterSwap_val_cases {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) {k : ℕ} (hk : k+1<m) (p : SchurCell shape) :
    (schurAdjacentLetterSwap F k hk p).val=(F p).val ∨
      (((F p).val=k ∨ (F p).val=k+1) ∧
        ((schurAdjacentLetterSwap F k hk p).val=k ∨
          (schurAdjacentLetterSwap F k hk p).val=k+1)) := by
  classical
  by_cases h : schurIsFreeAdjacentLetter F k p
  · right
    refine ⟨h.1,?_⟩
    unfold schurAdjacentLetterSwap
    rw [if_pos h]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · left
    rw [schurAdjacentLetterSwap_eq_of_fixed F hk h]

/-- Two increasing entries cannot lose their strict order under
adjacent-letter changes unless both belong to that pair. -/
private theorem swapAdjacent_strict_of_not_pair
    {x y x' y' k : ℕ} (h : x<y)
    (hx : x'=x ∨ ((x=k ∨ x=k+1) ∧ (x'=k ∨ x'=k+1)))
    (hy : y'=y ∨ ((y=k ∨ y=k+1) ∧ (y'=k ∨ y'=k+1)))
    (hpair : ¬ (x=k ∧ y=k+1)) :
    x'<y' := by
  omega

/-- Adjacent letters in one column of a straight partition must occupy
adjacent rows: any intervening row has a cell there and would require
an integer strictly between k and k+1. -/
private theorem schur_adjacent_letters_adjacent_rows {n m : ℕ}
    {shape : Fin n → ℕ} (hs : Antitone shape)
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} {p q : SchurCell shape} (hc : p.2.val=q.2.val) (hr : p.1<q.1)
    (hp : (F p).val=k) (hq : (F q).val=k+1) : q.1.val=p.1.val+1 := by
  have hr' : p.1.val<q.1.val := hr
  by_contra h
  let i : Fin n := ⟨p.1.val+1,by have H := q.1.isLt; omega⟩
  have hi₀ : p.1 < i := by change p.1.val<p.1.val+1; omega
  have hi₁ : i < q.1 := by change p.1.val+1<q.1.val; omega
  let c : SchurCell shape := ⟨i,⟨q.2.val,q.2.isLt.trans_le (hs hi₁.le)⟩⟩
  have hpc : F p<F c := hF.2 p c hc hi₀
  have hcq : F c<F q := hF.2 c q rfl hi₁
  have hpc' : (F p).val<(F c).val := hpc
  have hcq' : (F c).val<(F q).val := hcq
  omega

/-- All vertical inequalities survive the Bender–Knuth relabeling.
Both letters of a possibly dangerous pair are fixed. -/
theorem schurAdjacentLetterSwap_strict_columns {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) {p q : SchurCell shape}
    (hc : p.2.val=q.2.val) (hr : p.1<q.1) :
    schurAdjacentLetterSwap F k hk p<schurAdjacentLetterSwap F k hk q := by
  by_cases hpair : (F p).val=k ∧ (F q).val=k+1
  · have H := schurAdjacentLetterSwap_preserves_vertical_pair F hk
      (schur_adjacent_letters_adjacent_rows hs hF hc hr hpair.1 hpair.2)
      hc.symm hpair.1 hpair.2
    simpa only [H.1,H.2] using hF.2 p q hc hr
  · exact swapAdjacent_strict_of_not_pair (hF.2 p q hc hr)
      (schurAdjacentLetterSwap_val_cases F hk p) (schurAdjacentLetterSwap_val_cases F hk q) hpair

private theorem schurFreeEarlierCount_mono {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) {p q : SchurCell shape}
    (hr : p.1=q.1) (hc : p.2.val≤q.2.val) :
    schurFreeEarlierCount F k p≤schurFreeEarlierCount F k q := by
  rcases p with ⟨i,c⟩
  rcases q with ⟨j,d⟩
  change i=j at hr
  subst j
  unfold schurFreeEarlierCount
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hl,hlc⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_filter.mpr ⟨hl,lt_of_lt_of_le hlc hc⟩

/-- All horizontal inequalities survive the relabeling: free slots
are ordered by their ranks, while the paired lower/upper letters
bound the free part from the left/right. -/
theorem schurAdjacentLetterSwap_mono_rows {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) {p q : SchurCell shape}
    (hrow : p.1=q.1) (hcol : p.2.val≤q.2.val) :
    schurAdjacentLetterSwap F k hk p≤schurAdjacentLetterSwap F k hk q := by
  classical
  have Horig : (F p).val≤(F q).val := hF.1 p q hrow hcol
  change (schurAdjacentLetterSwap F k hk p).val ≤ (schurAdjacentLetterSwap F k hk q).val
  by_cases hp : schurIsFreeAdjacentLetter F k p
  · by_cases hq : schurIsFreeAdjacentLetter F k q
    · have hpos := schurFreeEarlierCount_mono F k hrow hcol
      have hcnt := congrArg (schurFreeHigherCount F k) hrow
      simp only [schurAdjacentLetterSwap,if_pos hp,if_pos hq]
      split_ifs <;> simp only [Fin.val_mk] <;> omega
    · rw [schurAdjacentLetterSwap_eq_of_fixed F hk hq]
      have hpold := hp.1
      have hpcases := schurAdjacentLetterSwap_val_cases F hk p
      by_cases hqval : k+1≤(F q).val
      · omega
      · have hqold : (F q).val=k := by omega
        have hqbelow : schurHasPairedBelow F k q := by
          by_contra hb
          apply hq
          refine ⟨Or.inl hqold,hb,?_⟩
          intro H
          have HH := H.1
          omega
        have hpold' : (F p).val=k := by omega
        exact (hp.2.1 (schur_paired_below_prefix hF hrow hcol hpold' hqbelow)).elim
  · rw [schurAdjacentLetterSwap_eq_of_fixed F hk hp]
    by_cases hq : schurIsFreeAdjacentLetter F k q
    · have hqold := hq.1
      have hqcases := schurAdjacentLetterSwap_val_cases F hk q
      by_cases hpval : (F p).val≤k
      · omega
      · have hpold : (F p).val=k+1 := by omega
        have hpabove : schurHasPairedAbove F k p := by
          by_contra ha
          apply hp
          refine ⟨Or.inr hpold,?_,ha⟩
          intro H
          have HH := H.1
          omega
        have hqold' : (F q).val=k+1 := by omega
        exact (hq.2.2 (schur_paired_above_suffix hs hF hrow hcol hqold' hpabove)).elim
    · rw [schurAdjacentLetterSwap_eq_of_fixed F hk hq]
      exact Horig

theorem schurAdjacentLetterSwap_semistandard {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) :
    SchurSemistandard shape (schurAdjacentLetterSwap F k hk) :=
  ⟨fun _ _ => schurAdjacentLetterSwap_mono_rows hs hF hk,
    fun _ _ => schurAdjacentLetterSwap_strict_columns hs hF hk⟩

#print axioms schurAdjacentLetterSwap_semistandard

#print axioms schurAdjacentLetterSwap_strict_columns

#print axioms schurAdjacentLetterSwap_preserves_vertical_pair

end Nuttall
