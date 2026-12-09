import Nuttall.MomentSchurAdjacentLetterRebalance
import Nuttall.MomentSchurFiniteOrderRank

namespace Nuttall

open scoped BigOperators

theorem schurAdjacentLetterRebalance_higherCount {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} (hF : SchurSemistandard shape F)
    {k : ℕ} (hk : k+1<m) (cut : Fin n → ℕ) (i : Fin n) :
    schurFreeHigherCount (schurAdjacentLetterRebalance F k hk cut) k i =
      (schurFreeAdjacentRow F k i).card - cut i := by
  classical
  let S := schurFreeAdjacentRow F k i
  let b := cut i
  unfold schurFreeHigherCount
  rw [schurAdjacentLetterRebalance_freeRow_eq hF hk cut]
  change (S.filter (fun j => (schurAdjacentLetterRebalance F k hk cut ⟨i,j⟩).val=k+1)).card =
    S.card-b
  have E : S.filter (fun j => (schurAdjacentLetterRebalance F k hk cut ⟨i,j⟩).val=k+1) =
      S.filter (fun j => b≤schurFiniteRank S j) := by
    apply Finset.filter_congr
    intro j hj
    have H : schurIsFreeAdjacentLetter F k ⟨i,j⟩ := (Finset.mem_filter.mp hj).2
    unfold schurAdjacentLetterRebalance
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

private theorem phaseFreeLetter_eq_lower_iff_count {n m : ℕ} {shape : Fin n → ℕ}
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

/-- Freeze the other letters and the vertical pairs. Only the free
adjacent entries can change inside this fiber. -/
def SchurAdjacentFiber {n m : ℕ} {shape : Fin n → ℕ}
    (F : SchurCell shape → Fin m) (k : ℕ) :=
  {G : SchurCell shape → Fin m //
    SchurSemistandard shape G ∧
    (∀ p, schurIsFreeAdjacentLetter G k p ↔ schurIsFreeAdjacentLetter F k p) ∧
    ∀ p, ¬schurIsFreeAdjacentLetter F k p → G p = F p}

private theorem phaseFiber_freeRow_eq {n m : ℕ} {shape : Fin n → ℕ}
    {F : SchurCell shape → Fin m} {k : ℕ} (G : SchurAdjacentFiber F k) (i : Fin n) :
    schurFreeAdjacentRow G.val k i = schurFreeAdjacentRow F k i := by
  classical
  ext j
  simpa only [schurFreeAdjacentRow,Finset.mem_filter,Finset.mem_univ,true_and] using
    G.property.2.1 ⟨i,j⟩

/-- Fiber decomposition without a separate branching theorem for
two letters. Under equal positive weights for the pair, every row cut
has the same weight. Thus each cut is independently uniform on a
finite interval in this fiber. -/
noncomputable def schurAdjacentFiberEquivCuts {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m}
    (hF : SchurSemistandard shape F) {k : ℕ} (hk : k+1<m) :
    (∀ i : Fin n, Fin ((schurFreeAdjacentRow F k i).card+1)) ≃ SchurAdjacentFiber F k where
  toFun cut :=
    ⟨schurAdjacentLetterRebalance F k hk (fun i => (cut i).val),
      schurAdjacentLetterRebalance_semistandard hs hF hk _,
      schurAdjacentLetterRebalance_free_iff hF hk _,
      fun p hp => schurAdjacentLetterRebalance_eq_of_fixed F hk _ hp⟩
  invFun G i := ⟨(schurFreeAdjacentRow F k i).card - schurFreeHigherCount G.val k i,
    Nat.lt_succ_of_le (Nat.sub_le ..)⟩
  left_inv cut := by
    funext i
    apply Fin.ext
    have H := schurAdjacentLetterRebalance_higherCount hF hk (fun i => (cut i).val) i
    change (schurFreeAdjacentRow F k i).card -
      schurFreeHigherCount (schurAdjacentLetterRebalance F k hk (fun i => (cut i).val)) k i =
      (cut i).val
    rw [H]
    have := (cut i).isLt
    omega
  right_inv G := by
    apply Subtype.ext
    funext p
    let d (i : Fin n) := (schurFreeAdjacentRow F k i).card - schurFreeHigherCount G.val k i
    change schurAdjacentLetterRebalance F k hk d p = G.val p
    by_cases h : schurIsFreeAdjacentLetter F k p
    · have hG := (G.property.2.1 p).mpr h
      have hR := phaseFiber_freeRow_eq G p.1
      have hpos : schurFreeEarlierCount G.val k p = schurFreeEarlierCount F k p := by
        unfold schurFreeEarlierCount
        rw [hR]
      have hK := phaseFreeLetter_eq_lower_iff_count G.property.1 hG
      rw [hR,hpos] at hK
      apply Fin.ext
      unfold schurAdjacentLetterRebalance
      rw [if_pos h]
      by_cases hh : schurFreeEarlierCount F k p < d p.1
      · rw [if_pos hh]
        exact (hK.mpr hh).symm
      · rw [if_neg hh]
        exact (hG.1.resolve_left (fun H => hh (hK.mp H))).symm
    · rw [schurAdjacentLetterRebalance_eq_of_fixed F hk d h]
      exact (G.property.2.2 p h).symm

/-- Equal weights for the two letters make the tableau monomial
constant on the fiber; paired and non-pair cells are fixed. -/
theorem schurAdjacentFiber_constant_weight {R : Type*} [CommMonoid R]
    {n m : ℕ} {shape : Fin n → ℕ} {F : SchurCell shape → Fin m}
    {k : ℕ} (hk : k+1<m) (G : SchurAdjacentFiber F k) (x : Fin m → R)
    (hx : x ⟨k,by omega⟩ = x ⟨k+1,hk⟩) :
    (∏ p, x (G.val p)) = ∏ p, x (F p) := by
  classical
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : schurIsFreeAdjacentLetter F k p
  · have hg := (G.property.2.1 p).mpr hp
    have H (a : Fin m) (ha : a.val=k ∨ a.val=k+1) : x a = x ⟨k,by omega⟩ := by
      rcases ha with h|h
      · rw [show a=⟨k,by omega⟩ from Fin.ext h]
      · rw [show a=⟨k+1,hk⟩ from Fin.ext h,← hx]
    exact (H (G.val p) hg.1).trans (H (F p) hp.1).symm
  · rw [G.property.2.2 p hp]

#print axioms schurAdjacentFiberEquivCuts

end Nuttall
