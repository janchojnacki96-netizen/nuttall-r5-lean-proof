import Nuttall.MomentSchurAdjacentLetterSwap

namespace Nuttall

open scoped BigOperators

/-- Relabel the free slots of each row by an arbitrary cut: assign
the lower letter before the cut and the higher one after it. This
exposes the product of row intervals in each fixed-skeleton fiber. -/
noncomputable def schurAdjacentLetterRebalance {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) (hk : k+1<m) (cut : Fin n → ℕ)
    (p : SchurCell shape) : Fin m := by
  classical
  exact if schurIsFreeAdjacentLetter F k p then
    if schurFreeEarlierCount F k p<cut p.1 then
      ⟨k,by omega⟩
    else ⟨k+1,hk⟩
  else F p

theorem schurAdjacentLetterRebalance_eq_of_fixed {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ)
    {p : SchurCell shape} (h : ¬schurIsFreeAdjacentLetter F k p) :
    schurAdjacentLetterRebalance F k hk cut p = F p := by
  simp [schurAdjacentLetterRebalance,h]

/-- Every originally paired column stays fixed at both positions. -/
theorem schurAdjacentLetterRebalance_preserves_vertical_pair {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ)
    {p q : SchurCell shape} (hr : q.1.val=p.1.val+1)
    (hc : q.2.val=p.2.val) (hp : (F p).val=k) (hq : (F q).val=k+1) :
    schurAdjacentLetterRebalance F k hk cut p=F p ∧ schurAdjacentLetterRebalance F k hk cut q=F q := by
  have P : schurHasPairedBelow F k p := ⟨hp,q,hr,hc,hq⟩
  have Q : schurHasPairedAbove F k q := ⟨hq,p,hr,hc.symm,hp⟩
  exact ⟨schurAdjacentLetterRebalance_eq_of_fixed F hk cut (fun h => h.2.1 P),
    schurAdjacentLetterRebalance_eq_of_fixed F hk cut (fun h => h.2.2 Q)⟩

/-- The transformation either fixes a value or stays within the
two-letter interval. -/
theorem schurAdjacentLetterRebalance_val_cases {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) (p : SchurCell shape) :
    (schurAdjacentLetterRebalance F k hk cut p).val=(F p).val ∨
      (((F p).val=k ∨ (F p).val=k+1) ∧
        ((schurAdjacentLetterRebalance F k hk cut p).val=k ∨
          (schurAdjacentLetterRebalance F k hk cut p).val=k+1)) := by
  classical
  by_cases h : schurIsFreeAdjacentLetter F k p
  · right
    refine ⟨h.1,?_⟩
    unfold schurAdjacentLetterRebalance
    rw [if_pos h]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · left
    rw [schurAdjacentLetterRebalance_eq_of_fixed F hk cut h]

/-- Two increasing entries cannot lose their strict order under
adjacent-letter changes unless both belong to that pair. -/
private theorem swapAdjacent_strict_of_not_pair_rebalance
    {x y x' y' k : ℕ} (h : x<y)
    (hx : x'=x ∨ ((x=k ∨ x=k+1) ∧ (x'=k ∨ x'=k+1)))
    (hy : y'=y ∨ ((y=k ∨ y=k+1) ∧ (y'=k ∨ y'=k+1)))
    (hpair : ¬ (x=k ∧ y=k+1)) :
    x'<y' := by
  omega

/-- Adjacent letters in one column of a straight partition must occupy
adjacent rows: any intervening row has a cell there and would require
an integer strictly between k and k+1. -/
private theorem schur_adjacent_letters_adjacent_rows_rebalance {n m : ℕ}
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
theorem schurAdjacentLetterRebalance_strict_columns {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) {p q : SchurCell shape}
    (hc : p.2.val=q.2.val) (hr : p.1<q.1) :
    schurAdjacentLetterRebalance F k hk cut p<schurAdjacentLetterRebalance F k hk cut q := by
  by_cases hpair : (F p).val=k ∧ (F q).val=k+1
  · have H := schurAdjacentLetterRebalance_preserves_vertical_pair F hk cut
      (schur_adjacent_letters_adjacent_rows_rebalance hs hF hc hr hpair.1 hpair.2)
      hc.symm hpair.1 hpair.2
    simpa only [H.1,H.2] using hF.2 p q hc hr
  · exact swapAdjacent_strict_of_not_pair_rebalance (hF.2 p q hc hr)
      (schurAdjacentLetterRebalance_val_cases F hk cut p) (schurAdjacentLetterRebalance_val_cases F hk cut q) hpair

private theorem schurFreeEarlierCount_mono_rebalance {n m : ℕ} {shape : Fin n → ℕ}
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
theorem schurAdjacentLetterRebalance_mono_rows {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) {p q : SchurCell shape}
    (hrow : p.1=q.1) (hcol : p.2.val≤q.2.val) :
    schurAdjacentLetterRebalance F k hk cut p≤schurAdjacentLetterRebalance F k hk cut q := by
  classical
  have Horig : (F p).val≤(F q).val := hF.1 p q hrow hcol
  change (schurAdjacentLetterRebalance F k hk cut p).val ≤ (schurAdjacentLetterRebalance F k hk cut q).val
  by_cases hp : schurIsFreeAdjacentLetter F k p
  · by_cases hq : schurIsFreeAdjacentLetter F k q
    · have hpos := schurFreeEarlierCount_mono_rebalance F k hrow hcol
      have hcnt := congrArg cut hrow
      simp only [schurAdjacentLetterRebalance,if_pos hp,if_pos hq]
      split_ifs <;> simp only [Fin.val_mk] <;> omega
    · rw [schurAdjacentLetterRebalance_eq_of_fixed F hk cut hq]
      have hpold := hp.1
      have hpcases := schurAdjacentLetterRebalance_val_cases F hk cut p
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
  · rw [schurAdjacentLetterRebalance_eq_of_fixed F hk cut hp]
    by_cases hq : schurIsFreeAdjacentLetter F k q
    · have hqold := hq.1
      have hqcases := schurAdjacentLetterRebalance_val_cases F hk cut q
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
    · rw [schurAdjacentLetterRebalance_eq_of_fixed F hk cut hq]
      exact Horig

theorem schurAdjacentLetterRebalance_semistandard {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) :
    SchurSemistandard shape (schurAdjacentLetterRebalance F k hk cut) :=
  ⟨fun _ _ => schurAdjacentLetterRebalance_mono_rows hs hF hk cut,
    fun _ _ => schurAdjacentLetterRebalance_strict_columns hs hF hk cut⟩

/-- If two consecutive rows have the two adjacent letters after the
swap, they already had that pair: both original values must be in
the two-letter interval and they were strictly increasing. -/
theorem schurAdjacentLetterRebalance_reflects_vertical_pair {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) {p q : SchurCell shape}
    (hr : q.1.val=p.1.val+1) (hc : p.2.val=q.2.val)
    (hp : (schurAdjacentLetterRebalance F k hk cut p).val=k)
    (hq : (schurAdjacentLetterRebalance F k hk cut q).val=k+1) :
    (F p).val=k ∧ (F q).val=k+1 := by
  have H := hF.2 p q hc (by change p.1.val<q.1.val; omega)
  have HI : (F p).val<(F q).val := H
  have P := schurAdjacentLetterRebalance_val_cases F hk cut p
  have Q := schurAdjacentLetterRebalance_val_cases F hk cut q
  omega

theorem schurAdjacentLetterRebalance_paired_below_iff {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) (p : SchurCell shape) :
    schurHasPairedBelow (schurAdjacentLetterRebalance F k hk cut) k p ↔
      schurHasPairedBelow F k p := by
  constructor
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    obtain ⟨hp',hq'⟩ := schurAdjacentLetterRebalance_reflects_vertical_pair hF hk cut hr hc.symm hp hq
    exact ⟨hp',q,hr,hc,hq'⟩
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    have H' := schurAdjacentLetterRebalance_preserves_vertical_pair F hk cut hr hc hp hq
    exact ⟨by simpa only [H'.1] using hp,q,hr,hc,by simpa only [H'.2] using hq⟩

theorem schurAdjacentLetterRebalance_paired_above_iff {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) (p : SchurCell shape) :
    schurHasPairedAbove (schurAdjacentLetterRebalance F k hk cut) k p ↔
      schurHasPairedAbove F k p := by
  constructor
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    obtain ⟨hq',hp'⟩ := schurAdjacentLetterRebalance_reflects_vertical_pair hF hk cut hr hc hq hp
    exact ⟨hp',q,hr,hc,hq'⟩
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    have H' := schurAdjacentLetterRebalance_preserves_vertical_pair F hk cut hr hc.symm hq hp
    exact ⟨by simpa only [H'.2] using hp,q,hr,hc,by simpa only [H'.1] using hq⟩

theorem schurAdjacentLetterRebalance_free_iff {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) (p : SchurCell shape) :
    schurIsFreeAdjacentLetter (schurAdjacentLetterRebalance F k hk cut) k p ↔
      schurIsFreeAdjacentLetter F k p := by
  unfold schurIsFreeAdjacentLetter
  rw [schurAdjacentLetterRebalance_paired_below_iff hF hk cut,
    schurAdjacentLetterRebalance_paired_above_iff hF hk cut]
  have H := schurAdjacentLetterRebalance_val_cases F hk cut p
  constructor
  · rintro ⟨V,hB,hA⟩
    exact ⟨by omega,hB,hA⟩
  · rintro ⟨V,hB,hA⟩
    exact ⟨by omega,hB,hA⟩

theorem schurAdjacentLetterRebalance_freeRow_eq {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) (i : Fin n) :
    schurFreeAdjacentRow (schurAdjacentLetterRebalance F k hk cut) k i =
      schurFreeAdjacentRow F k i := by
  classical
  ext j
  simpa only [schurFreeAdjacentRow,Finset.mem_filter,Finset.mem_univ,true_and] using
    schurAdjacentLetterRebalance_free_iff hF hk cut ⟨i,j⟩

#print axioms schurAdjacentLetterRebalance_semistandard
#print axioms schurAdjacentLetterRebalance_freeRow_eq

end Nuttall
