import Nuttall.MomentSchurGrowthTableauPair

namespace Nuttall

open scoped BigOperators

private theorem schurPrefixRows_agree_tableau {a L : ℕ} {μ : Fin L → ℕ}
    {F G : SchurCell μ → Fin a} (hF : SchurSemistandard μ F)
    (hG : SchurSemistandard μ G)
    (H : ∀ t≤a, schurTableauPrefixRows F t = schurTableauPrefixRows G t) : F=G := by
  funext c
  have E {t : ℕ} {T : SchurCell μ → Fin a} (hT : SchurSemistandard μ T) :
      (T c).val < t ↔ c.2.val < schurTableauPrefixRows T t c.1.val := by
    rw [schurTableauPrefixRows,dif_pos c.1.isLt]
    have B : (T c).val < t ↔ c.2 ∈ schurTableauRowPrefix T c.1 t := by
      simp only [schurTableauRowPrefix,Finset.mem_filter,Finset.mem_univ,true_and]
    exact B.trans (schurTableauRowPrefix_mem_iff hT c.1 c.2 t)
  have D {t : ℕ} (ht : t≤a) : (F c).val<t ↔ (G c).val<t :=
    (E hF).trans ((by rw [H t ht] :
      c.2.val < schurTableauPrefixRows F t c.1.val ↔
      c.2.val < schurTableauPrefixRows G t c.1.val).trans (E hG).symm)
  apply Fin.ext
  exact le_antisymm (Nat.le_of_lt_succ ((D (G c).isLt).mpr (Nat.lt_succ_self _)))
    (Nat.le_of_lt_succ ((D (F c).isLt).mp (Nat.lt_succ_self _)))

/-- The two reverse letter-prefix chains determine both the common
shape and every letter of the original tableau pair. -/
theorem schurBoundariesOfTableauPair_injective (n m L : ℕ) :
    Function.Injective (@schurBoundariesOfTableauPair n m L) := by
  rintro ⟨μ,F,G⟩ ⟨ν,F',G'⟩ H
  have E : μ=ν := by
    apply Subtype.ext
    funext i
    have D := congrArg (fun B : SchurPairedBoundaries n m => B.right 0 i.val) H
    change schurTableauPrefixRows F.val (n-0) i.val =
      schurTableauPrefixRows F'.val (n-0) i.val at D
    simp only [Nat.sub_zero] at D
    exact (schurGrowthChainRead_end μ.property F.property i).symm.trans
      (D.trans (schurGrowthChainRead_end ν.property F'.property i))
  subst ν
  have HF : F=F' := by
    apply Subtype.ext
    apply schurPrefixRows_agree_tableau F.property F'.property
    intro t ht
    have D := congrArg (fun B : SchurPairedBoundaries n m => B.right (n-t)) H
    change schurTableauPrefixRows F.val (n-(n-t)) =
      schurTableauPrefixRows F'.val (n-(n-t)) at D
    rwa [show n-(n-t)=t by omega] at D
  have HG : G=G' := by
    apply Subtype.ext
    apply schurPrefixRows_agree_tableau G.property G'.property
    intro t ht
    have D := congrArg (fun B : SchurPairedBoundaries n m => B.bottom (m-t)) H
    change schurTableauPrefixRows G.val (m-(m-t)) =
      schurTableauPrefixRows G'.val (m-(m-t)) at D
    rwa [show m-(m-t)=t by omega] at D
  rw [HF,HG]

/-- The precise finite-alphabet matrix/tableau correspondence. The
entries may be arbitrary natural numbers; the row dimension bounds
only the number of rows of the Young diagram. -/
noncomputable def schurGrowthTableauEquiv_rows {n m L : ℕ} (hn : n≤L) :
    (Fin n → Fin m → ℕ) ≃ SchurGrowthTableauPair n m L :=
  (schurGrowthBoundaryEquiv n m).trans
    { toFun := schurTableauPairOfBoundaries L
      invFun := schurBoundariesOfTableauPair
      left_inv := schurBoundariesOfTableauPair_read_rows hn
      right_inv := fun P => schurBoundariesOfTableauPair_injective n m L
        (schurBoundariesOfTableauPair_read_rows hn _) }

noncomputable def schurGrowthTableauEquiv {n m L : ℕ} (hn : n≤L) (_hm : m≤L) :
    (Fin n → Fin m → ℕ) ≃ SchurGrowthTableauPair n m L :=
  schurGrowthTableauEquiv_rows hn

#print axioms schurGrowthTableauEquiv_rows

end Nuttall
