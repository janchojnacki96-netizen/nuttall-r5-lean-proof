import Nuttall.MomentSchurGrowthTableau
import Mathlib.Order.Interval.Finset.Fin

namespace Nuttall

open scoped BigOperators Classical

/-- Prefix of one tableau row consisting of the entries below a given
letter cutoff, including the empty and full prefixes. -/
noncomputable def schurTableauRowPrefix {n m : ℕ} {μ : Fin n → ℕ}
    (F : SchurCell μ → Fin m) (i : Fin n) (t : ℕ) : Finset (Fin (μ i)) :=
  Finset.univ.filter (fun j => (F ⟨i,j⟩).val < t)

theorem schurTableauRowPrefix_mem_iff {n m : ℕ} {μ : Fin n → ℕ}
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F)
    (i : Fin n) (j : Fin (μ i)) (t : ℕ) :
    j ∈ schurTableauRowPrefix F i t ↔ j.val < (schurTableauRowPrefix F i t).card := by
  constructor
  · intro hj
    have H : Finset.Iic j ⊆ schurTableauRowPrefix F i t := by
      intro q hq
      have hqj : q≤j := Finset.mem_Iic.mp hq
      have hval : (F ⟨i,q⟩).val ≤ (F ⟨i,j⟩).val := hF.1 _ _ rfl hqj
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hval.trans_lt hj'⟩
    have J := Finset.card_le_card H
    rw [Fin.card_Iic] at J
    exact Nat.lt_of_succ_le J
  · intro hj
    by_contra hn
    have H : schurTableauRowPrefix F i t ⊆ Finset.Iio j := by
      intro q hq
      apply Finset.mem_Iio.mpr
      by_contra! h
      have hval : (F ⟨i,j⟩).val ≤ (F ⟨i,q⟩).val := hF.1 _ _ rfl h
      exact hn (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hval.trans_lt (Finset.mem_filter.mp hq).2⟩)
    have J := Finset.card_le_card H
    rw [Fin.card_Iio] at J
    exact (not_lt_of_ge J) hj

private theorem schurTableauRowPrefix_card_le {n m : ℕ} {μ : Fin n → ℕ}
    (F : SchurCell μ → Fin m) (i : Fin n) (t : ℕ) :
    (schurTableauRowPrefix F i t).card ≤ μ i := by
  have H := Finset.card_le_univ (schurTableauRowPrefix F i t)
  simpa only [Fintype.card_fin] using H

private theorem schurTableauRowPrefix_upper {n m : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F)
    {i j : Fin n} (hij : i<j) {s t : ℕ} (ht : t≤s+1) :
    (schurTableauRowPrefix F j t).card ≤ (schurTableauRowPrefix F i s).card := by
  apply le_of_not_gt
  intro H
  let k := (schurTableauRowPrefix F i s).card
  have hkj : k<μ j := H.trans_le (schurTableauRowPrefix_card_le F j t)
  have hki : k<μ i := hkj.trans_le (hμ hij.le)
  let a : Fin (μ i) := ⟨k,hki⟩
  let b : Fin (μ j) := ⟨k,hkj⟩
  have hb : b ∈ schurTableauRowPrefix F j t :=
    (schurTableauRowPrefix_mem_iff hF j b t).mpr H
  have hd : (F ⟨j,b⟩).val < t := (Finset.mem_filter.mp hb).2
  have hc : (F ⟨i,a⟩).val < (F ⟨j,b⟩).val := hF.2 _ _ rfl hij
  have ha : a ∈ schurTableauRowPrefix F i s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  exact (lt_irrefl k) ((schurTableauRowPrefix_mem_iff hF i a s).mp ha)

noncomputable def schurTableauPrefixRows {n m : ℕ} {μ : Fin n → ℕ}
    (F : SchurCell μ → Fin m) (t i : ℕ) : ℕ :=
  if hi : i<n then (schurTableauRowPrefix F ⟨i,hi⟩ t).card else 0

/-- Every semistandard tableau yields the unique chain of its
letter-prefix partitions, with empty initial shape. -/
noncomputable def schurGrowthChainRead {n m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) : SchurGrowthChain m where
  rows := schurTableauPrefixRows F
  start := by
    funext i
    by_cases hi : i<n <;> simp [schurTableauPrefixRows,schurTableauRowPrefix,hi]
  strips := by
    intro t i
    constructor
    · by_cases hi : i+1<n
      · have hi' : i<n := by omega
        simp only [schurTableauPrefixRows, dif_pos hi,dif_pos hi']
        exact schurTableauRowPrefix_upper hμ hF (show (⟨i,hi'⟩ : Fin n) < ⟨i+1,hi⟩ from Nat.lt_succ_self _) le_rfl
      · simp [schurTableauPrefixRows,hi]
    · by_cases hi : i<n
      · simp only [schurTableauPrefixRows,dif_pos hi]
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans (Nat.lt_succ_self _)⟩
      · simp [schurTableauPrefixRows,hi]
  antitoneRow := by
    intro t i j hij
    rcases lt_or_eq_of_le hij with h|rfl
    · by_cases hj : j<n
      · have hi : i<n := h.trans hj
        simp only [schurTableauPrefixRows,dif_pos hi,dif_pos hj]
        exact schurTableauRowPrefix_upper hμ hF (show (⟨i,hi⟩ : Fin n) < ⟨j,hj⟩ from h) (Nat.le_succ t)
      · simp [schurTableauPrefixRows,hj]
    · exact le_rfl

theorem schurGrowthChainRead_end {n m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) (i : Fin n) :
    (schurGrowthChainRead hμ hF).rows m i.val = μ i := by
  change schurTableauPrefixRows F m i.val = _
  rw [schurTableauPrefixRows,dif_pos i.isLt]
  unfold schurTableauRowPrefix
  rw [Finset.filter_true_of_mem (fun j _ => (F ⟨i,j⟩).isLt),
    Finset.card_univ,Fintype.card_fin]

/-- The box count increases by exactly the number of copies of the
new letter, with no overlapping contributions. -/
theorem schurTableauRowPrefix_card_succ {n m : ℕ} {μ : Fin n → ℕ}
    (F : SchurCell μ → Fin m) (i : Fin n) (t : ℕ) :
    (schurTableauRowPrefix F i (t+1)).card =
      (schurTableauRowPrefix F i t).card +
        (Finset.univ.filter (fun j : Fin (μ i) => (F ⟨i,j⟩).val=t)).card := by
  let S : Finset (Fin (μ i)) := Finset.univ.filter (fun j => (F ⟨i,j⟩).val=t)
  have E : schurTableauRowPrefix F i (t+1)=schurTableauRowPrefix F i t ∪ S := by
    ext j
    simp only [schurTableauRowPrefix,S,Finset.mem_filter,
      Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have H : Disjoint (schurTableauRowPrefix F i t) S := by
    refine Finset.disjoint_left.mpr ?_
    intro j h h'
    have h₁ := (Finset.mem_filter.mp h).2
    have h₂ := (Finset.mem_filter.mp h').2
    omega
  rw [E,Finset.card_union_of_disjoint H]

private def schurGrowthReadCell {n m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) (c : SchurCell μ) :
    SchurCell (fun i : Fin n => (schurGrowthChainRead hμ hF).rows m i.val) :=
  ⟨c.1, ⟨c.2.val,
    lt_of_lt_of_eq c.2.isLt (schurGrowthChainRead_end hμ hF c.1).symm⟩⟩

/-- Reading a tableau as a growth chain and then taking each cell's
first arrival reproduces all letters of the original tableau. -/
theorem schurGrowthRead_tableau {n m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) (c : SchurCell μ) :
    (schurGrowthChainRead hμ hF).tableau (schurGrowthReadCell hμ hF c) = F c := by
  let H := schurGrowthChainRead hμ hF
  let d := schurGrowthReadCell hμ hF c
  have B {t : ℕ} (ht : t≤m) : (H.tableau d).val<t ↔ (F c).val<t := by
    rw [H.tableau_lt_iff d ht]
    change c.2.val < schurTableauPrefixRows F t c.1.val ↔ _
    rw [schurTableauPrefixRows,dif_pos c.1.isLt]
    exact (schurTableauRowPrefix_mem_iff hF c.1 c.2 t).symm.trans (by
      simp only [schurTableauRowPrefix,Finset.mem_filter,Finset.mem_univ,true_and])
  apply Fin.ext
  exact le_antisymm
    (Nat.le_of_lt_succ ((B (F c).isLt).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((B (H.tableau d).isLt).mp (Nat.lt_succ_self _)))

/-- The other direction: reading the arrival tableau recovers each
partition in the original chain up to its named terminal time. -/
theorem schurGrowthTableau_prefix_card {n m : ℕ} (H : SchurGrowthChain m)
    (i : Fin n) {t : ℕ} (ht : t≤m) :
    (schurTableauRowPrefix H.tableau i t).card = H.rows t i.val := by
  have HC := H.mono_time i.val ht
  by_cases h : H.rows t i.val < H.rows m i.val
  · let j : Fin (H.rows m i.val) := ⟨H.rows t i.val,h⟩
    have E : schurTableauRowPrefix H.tableau i t=Finset.Iio j := by
      ext k
      simp only [schurTableauRowPrefix,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_Iio]
      exact H.tableau_lt_iff ⟨i,k⟩ ht
    rw [E,Fin.card_Iio]
  · have E : H.rows t i.val=H.rows m i.val := le_antisymm HC (le_of_not_gt h)
    unfold schurTableauRowPrefix
    rw [Finset.filter_true_of_mem (fun j _ =>
      (H.tableau_lt_iff ⟨i,j⟩ ht).mpr (by rw [E]; exact j.isLt)),
      Finset.card_univ,Fintype.card_fin,E]

#print axioms schurTableauRowPrefix_mem_iff
#print axioms schurGrowthChainRead_end
#print axioms schurGrowthRead_tableau
#print axioms schurGrowthTableau_prefix_card

end Nuttall
