import Nuttall.MomentSchurAdjacentLetterInvariant
import Nuttall.MomentSchurFiniteOrderRank

namespace Nuttall

open scoped BigOperators

/-- After relabeling, the number of unpaired upper letters is the
old number of unpaired lower letters. -/
theorem schurAdjacentLetterSwap_higherCount {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (i : Fin n) :
    schurFreeHigherCount (schurAdjacentLetterSwap F k hk) k i =
      (schurFreeAdjacentRow F k i).card - schurFreeHigherCount F k i := by
  classical
  let S := schurFreeAdjacentRow F k i
  let b := schurFreeHigherCount F k i
  unfold schurFreeHigherCount
  rw [schurAdjacentLetterSwap_freeRow_eq hF hk]
  change (S.filter (fun j => (schurAdjacentLetterSwap F k hk ⟨i,j⟩).val=k+1)).card =
    S.card-b
  have E : S.filter (fun j => (schurAdjacentLetterSwap F k hk ⟨i,j⟩).val=k+1) =
      S.filter (fun j => b≤schurFiniteRank S j) := by
    apply Finset.filter_congr
    intro j hj
    have H : schurIsFreeAdjacentLetter F k ⟨i,j⟩ := (Finset.mem_filter.mp hj).2
    unfold schurAdjacentLetterSwap
    rw [if_pos H]
    change (if schurFiniteRank S j<b then (⟨k,by omega⟩ : Fin m) else ⟨k+1,hk⟩).val=k+1 ↔ _
    by_cases h : schurFiniteRank S j<b
    · rw [if_pos h]
      change k=k+1 ↔ b≤schurFiniteRank S j
      exact iff_of_false (by omega) (not_le_of_gt h)
    · rw [if_neg h]
      change k+1=k+1 ↔ b≤schurFiniteRank S j
      exact iff_of_true rfl (le_of_not_gt h)
  rw [E,schurFiniteRank_filter_card_ge]

private theorem schurFreeLetter_eq_lower_iff_count {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} {p : SchurCell shape} (hp : schurIsFreeAdjacentLetter F k p) :
    (F p).val=k ↔ schurFreeEarlierCount F k p <
      (schurFreeAdjacentRow F k p.1).card - schurFreeHigherCount F k p.1 := by
  classical
  let S := schurFreeAdjacentRow F k p.1
  let A := S.filter (fun j => j<p.2)
  let B := S.filter (fun j => ¬(F ⟨p.1,j⟩).val=k+1)
  have he : B.card = S.card - schurFreeHigherCount F k p.1 := by
    have H := S.card_filter_add_card_filter_not (fun j => (F ⟨p.1,j⟩).val=k+1)
    change schurFreeHigherCount F k p.1+B.card=S.card at H
    omega
  have hA : schurFreeEarlierCount F k p=A.card := rfl
  change (F p).val=k ↔ schurFreeEarlierCount F k p < S.card-schurFreeHigherCount F k p.1
  rw [hA,← he]
  constructor
  · intro h
    have HAB : A⊆B := by
      intro j hj
      obtain ⟨hjS,hjp⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hjS,?_⟩
      intro hbad
      have H : (F ⟨p.1,j⟩).val≤(F p).val := hF.1 ⟨p.1,j⟩ p rfl (le_of_lt hjp)
      omega
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset HAB).mpr ?_)
    refine ⟨p.2,Finset.mem_filter.mpr ⟨?_,by rw [h]; omega⟩,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
    · intro H
      exact lt_irrefl _ (Finset.mem_filter.mp H).2
  · intro hh
    by_contra hn
    have hph : (F p).val=k+1 := hp.1.resolve_left hn
    have HBA : B⊆A := by
      intro j hj
      obtain ⟨hjS,hjN⟩ := Finset.mem_filter.mp hj
      have hfree : schurIsFreeAdjacentLetter F k ⟨p.1,j⟩ := (Finset.mem_filter.mp hjS).2
      have H : (F ⟨p.1,j⟩).val=k := hfree.1.resolve_right hjN
      refine Finset.mem_filter.mpr ⟨hjS,lt_of_not_ge ?_⟩
      intro hjp
      have hmon : (F p).val≤(F ⟨p.1,j⟩).val := hF.1 p ⟨p.1,j⟩ rfl hjp
      omega
    exact (not_lt_of_ge (Finset.card_le_card HBA)) hh

/-- The transformation swaps the multiplicities and is an involution
on semistandard fillings. The order of computations is irrelevant
here: it is a purely finite combinatorial identity. -/
theorem schurAdjacentLetterSwap_involutive_on_filling
    {n m : ℕ} {shape : Fin n → ℕ} {F : SchurCell shape → Fin m}
    (hF : SchurSemistandard shape F) {k : ℕ} (hk : k+1<m) :
    schurAdjacentLetterSwap (schurAdjacentLetterSwap F k hk) k hk = F := by
  classical
  let G := schurAdjacentLetterSwap F k hk
  funext p
  have hfree := schurAdjacentLetterSwap_free_iff hF hk p
  by_cases hp : schurIsFreeAdjacentLetter F k p
  · have hG : schurIsFreeAdjacentLetter G k p := hfree.mpr hp
    have hcnt := schurAdjacentLetterSwap_higherCount hF hk p.1
    have hpos : schurFreeEarlierCount G k p = schurFreeEarlierCount F k p := by
      unfold schurFreeEarlierCount
      rw [schurAdjacentLetterSwap_freeRow_eq hF hk]
    have H := schurFreeLetter_eq_lower_iff_count hF hp
    apply Fin.ext
    rw [show (schurAdjacentLetterSwap G k hk p).val = (if schurIsFreeAdjacentLetter G k p then if schurFreeEarlierCount G k p < schurFreeHigherCount G k p.1 then (k:ℕ) else k+1 else (G p).val) by unfold schurAdjacentLetterSwap; split_ifs <;> rfl]
    rw [if_pos hG, hpos, hcnt]
    split_ifs with h
    · exact (H.mpr h).symm
    · have h' : (F p).val≠k := fun he => h (H.mp he)
      exact (hp.1.resolve_left h').symm
  · have hG : ¬schurIsFreeAdjacentLetter G k p := fun h => hp (hfree.mp h)
    rw [schurAdjacentLetterSwap_eq_of_fixed G hk hG]
    exact schurAdjacentLetterSwap_eq_of_fixed F hk hp

#print axioms schurAdjacentLetterSwap_higherCount
#print axioms schurAdjacentLetterSwap_involutive_on_filling

end Nuttall
