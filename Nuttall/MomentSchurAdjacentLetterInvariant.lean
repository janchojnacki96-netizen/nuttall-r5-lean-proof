import Nuttall.MomentSchurAdjacentLetterSwap

namespace Nuttall

open scoped BigOperators

/-- If two consecutive rows have the two adjacent letters after the
swap, they already had that pair: both original values must be in
the two-letter interval and they were strictly increasing. -/
theorem schurAdjacentLetterSwap_reflects_vertical_pair {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) {p q : SchurCell shape}
    (hr : q.1.val=p.1.val+1) (hc : p.2.val=q.2.val)
    (hp : (schurAdjacentLetterSwap F k hk p).val=k)
    (hq : (schurAdjacentLetterSwap F k hk q).val=k+1) :
    (F p).val=k ∧ (F q).val=k+1 := by
  have H := hF.2 p q hc (by change p.1.val<q.1.val; omega)
  have HI : (F p).val<(F q).val := H
  have P := schurAdjacentLetterSwap_val_cases F hk p
  have Q := schurAdjacentLetterSwap_val_cases F hk q
  omega

theorem schurAdjacentLetterSwap_paired_below_iff {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (p : SchurCell shape) :
    schurHasPairedBelow (schurAdjacentLetterSwap F k hk) k p ↔
      schurHasPairedBelow F k p := by
  constructor
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    obtain ⟨hp',hq'⟩ := schurAdjacentLetterSwap_reflects_vertical_pair hF hk hr hc.symm hp hq
    exact ⟨hp',q,hr,hc,hq'⟩
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    have H' := schurAdjacentLetterSwap_preserves_vertical_pair F hk hr hc hp hq
    exact ⟨by simpa only [H'.1] using hp,q,hr,hc,by simpa only [H'.2] using hq⟩

theorem schurAdjacentLetterSwap_paired_above_iff {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (p : SchurCell shape) :
    schurHasPairedAbove (schurAdjacentLetterSwap F k hk) k p ↔
      schurHasPairedAbove F k p := by
  constructor
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    obtain ⟨hq',hp'⟩ := schurAdjacentLetterSwap_reflects_vertical_pair hF hk hr hc hq hp
    exact ⟨hp',q,hr,hc,hq'⟩
  · intro H
    obtain ⟨hp,q,hr,hc,hq⟩ := H
    have H' := schurAdjacentLetterSwap_preserves_vertical_pair F hk hr hc.symm hq hp
    exact ⟨by simpa only [H'.2] using hp,q,hr,hc,by simpa only [H'.1] using hq⟩

theorem schurAdjacentLetterSwap_free_iff {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (p : SchurCell shape) :
    schurIsFreeAdjacentLetter (schurAdjacentLetterSwap F k hk) k p ↔
      schurIsFreeAdjacentLetter F k p := by
  unfold schurIsFreeAdjacentLetter
  rw [schurAdjacentLetterSwap_paired_below_iff hF hk,
    schurAdjacentLetterSwap_paired_above_iff hF hk]
  have H := schurAdjacentLetterSwap_val_cases F hk p
  constructor
  · rintro ⟨V,hB,hA⟩
    exact ⟨by omega,hB,hA⟩
  · rintro ⟨V,hB,hA⟩
    exact ⟨by omega,hB,hA⟩

theorem schurAdjacentLetterSwap_freeRow_eq {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (i : Fin n) :
    schurFreeAdjacentRow (schurAdjacentLetterSwap F k hk) k i =
      schurFreeAdjacentRow F k i := by
  classical
  ext j
  simpa only [schurFreeAdjacentRow,Finset.mem_filter,Finset.mem_univ,true_and] using
    schurAdjacentLetterSwap_free_iff hF hk ⟨i,j⟩

#print axioms schurAdjacentLetterSwap_freeRow_eq

end Nuttall
