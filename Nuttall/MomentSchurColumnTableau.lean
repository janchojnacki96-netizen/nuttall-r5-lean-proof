import Nuttall.MomentSchurColumnDominance
import Nuttall.MomentSchurColumnHeight

namespace Nuttall

open scoped BigOperators

/-- Encode a semistandard tableau by the subset of ordered letters in
each column. Prefix dominance enforces the row inequalities. -/
def SchurColumnTableauCondition {n r m : ℕ} (μ : Fin n → ℕ)
    (C : Fin r → Finset (Fin m)) : Prop :=
  (∀ j, (C j).card=schurColumnHeight μ j) ∧
  (∀ j k, j≤k → SchurColumnNoLater (C j) (C k))

abbrev SchurColumnTableaux {n : ℕ} (r m : ℕ) (μ : Fin n → ℕ) :=
  {C : Fin r → Finset (Fin m) // SchurColumnTableauCondition μ C}

private def schurTableauColumn {n r : ℕ} {μ : Fin n → ℕ}
    (hwidth : ∀ i, μ i≤r) (p : SchurCell μ) : Fin r :=
  ⟨p.2.val,p.2.isLt.trans_le (hwidth p.1)⟩

/-- Read the letter at a cell as the corresponding order statistic
of the column subset. -/
def schurColumnTableauFill {n r m : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r) (C : SchurColumnTableaux r m μ)
    (p : SchurCell μ) : Fin m :=
  let j := schurTableauColumn hwidth p
  (C.val j).orderEmbOfFin (C.property.1 j)
    ⟨p.1.val,(schurColumnHeight_mem_iff hμ j p.1).mp p.2.isLt⟩

private theorem schurColumnTableauFill_of_column {n r m : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r) (C : SchurColumnTableaux r m μ)
    (p : SchurCell μ) (j : Fin r) (hj : p.2.val=j.val) :
    schurColumnTableauFill hμ hwidth C p =
      (C.val j).orderEmbOfFin (C.property.1 j)
        ⟨p.1.val,(schurColumnHeight_mem_iff hμ j p.1).mp (hj ▸ p.2.isLt)⟩ := by
  have E : j=schurTableauColumn hwidth p := Fin.ext hj.symm
  subst j
  rfl

theorem schurColumnTableauFill_semistandard {n r m : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r) (C : SchurColumnTableaux r m μ) :
    SchurSemistandard μ (schurColumnTableauFill hμ hwidth C) := by
  constructor
  · intro p q hr hc
    let j := schurTableauColumn hwidth p
    let k := schurTableauColumn hwidth q
    let i : Fin (schurColumnHeight μ j) :=
      ⟨p.1.val,(schurColumnHeight_mem_iff hμ j p.1).mp p.2.isLt⟩
    let l : Fin (schurColumnHeight μ k) :=
      ⟨q.1.val,(schurColumnHeight_mem_iff hμ k q.1).mp q.2.isLt⟩
    -- Cast the row indices from the specified heights to the subset cards.
    have hi : ((i.cast (C.property.1 j).symm).val)=((l.cast (C.property.1 k).symm).val) :=
      congrArg Fin.val hr
    have H := schurColumnNoLater_orderEmbOfFin (C.property.2 j k hc) hi
    change (C.val j).orderEmbOfFin (C.property.1 j) i ≤
      (C.val k).orderEmbOfFin (C.property.1 k) l
    have Ej : (C.val j).orderEmbOfFin (C.property.1 j) i =
        (C.val j).orderEmbOfFin rfl (i.cast (C.property.1 j).symm) :=
      (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl
    have Ek : (C.val k).orderEmbOfFin (C.property.1 k) l =
        (C.val k).orderEmbOfFin rfl (l.cast (C.property.1 k).symm) :=
      (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl
    rw [Ej,Ek]
    exact H
  · intro p q hc hr
    let j := schurTableauColumn hwidth p
    rw [schurColumnTableauFill_of_column hμ hwidth C p j rfl,
        schurColumnTableauFill_of_column hμ hwidth C q j hc.symm]
    apply (Finset.orderEmbOfFin (C.val j) (C.property.1 j)).strictMono
    exact hr

/-- Complement within the alphabet and reverse the column order.
The height statement and the prefix-count reversal verify both
conditions of the encoded complement. -/
def schurColumnTableaux_complement {n r : ℕ} {μ : Fin n → ℕ}
    (C : SchurColumnTableaux r n μ) :
    SchurColumnTableaux r n (schurRotatedRectangleShape r μ) :=
  ⟨fun j => (C.val j.rev)ᶜ, by
    constructor
    · intro j
      rw [Finset.card_compl,Fintype.card_fin,C.property.1,schurColumnHeight_rotated_complement]
    · intro j k hjk
      exact schurColumnNoLater_complement (C.property.2 k.rev j.rev (Fin.rev_le_rev.mpr hjk))⟩

#print axioms schurColumnTableauFill_semistandard
#print axioms schurColumnTableaux_complement

end Nuttall
