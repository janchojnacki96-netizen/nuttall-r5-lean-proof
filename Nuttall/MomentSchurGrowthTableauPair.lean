import Nuttall.MomentSchurGrowthMinimalRows

namespace Nuttall

abbrev SchurGrowthTableauPair (n m L : ℕ) :=
  Σ μ : {μ : Fin L → ℕ // Antitone μ},
    {F : SchurCell μ.val → Fin n // SchurSemistandard μ.val F} ×
      {F : SchurCell μ.val → Fin m // SchurSemistandard μ.val F}

/-- Change only the proof of membership in an extensionally equal
shape. The row and column coordinates are definitionally unchanged. -/
def schurGrowthAlignCell {L : ℕ} {μ ν : Fin L → ℕ} (H : μ=ν)
    (c : SchurCell μ) : SchurCell ν :=
  ⟨c.1,⟨c.2.val,by rw [← H]; exact c.2.isLt⟩⟩

theorem schurGrowthAlign_semistandard {L a : ℕ} {μ ν : Fin L → ℕ} (H : μ=ν)
    {F : SchurCell ν → Fin a} (hF : SchurSemistandard ν F) :
    SchurSemistandard μ (F ∘ schurGrowthAlignCell H) :=
  ⟨fun _ _ h₁ h₂ => hF.1 _ _ h₁ h₂, fun _ _ h₁ h₂ => hF.2 _ _ h₁ h₂⟩

theorem schurGrowthAlign_prefix_rows {L a : ℕ} {μ ν : Fin L → ℕ} (H : μ=ν)
    (F : SchurCell ν → Fin a) (j : ℕ) :
    schurTableauPrefixRows (F ∘ schurGrowthAlignCell H) j = schurTableauPrefixRows F j := by
  subst ν
  have E : F ∘ schurGrowthAlignCell (rfl : μ=μ) = F := by
    funext c
    cases c
    rfl
  rw [E]

/-- Read the two forward boundaries as semistandard tableaux of
the same terminal partition. -/
noncomputable def schurTableauPairOfBoundaries {n m : ℕ} (L : ℕ)
    (B : SchurPairedBoundaries n m) : SchurGrowthTableauPair n m L := by
  let R := B.rowChain
  let C := B.colChain
  let μ : Fin L → ℕ := fun i => R.rows n i.val
  let ν : Fin L → ℕ := fun i => C.rows m i.val
  have H : μ=ν := funext (fun i => (congrFun B.chain_ends i.val).symm)
  exact ⟨⟨μ,fun _ _ h => R.antitoneRow n h⟩,
    ⟨R.tableau,R.tableau_semistandard⟩,
    ⟨C.tableau ∘ schurGrowthAlignCell H,schurGrowthAlign_semistandard H C.tableau_semistandard⟩⟩

private theorem schurGrowthTableauReverse_strip {a L : ℕ} {μ : Fin L → ℕ}
    (hμ : Antitone μ) {F : SchurCell μ → Fin a} (hF : SchurSemistandard μ F)
    (j : ℕ) :
    schurGrowthInterlaces (schurTableauPrefixRows F (a-(j+1)))
      (schurTableauPrefixRows F (a-j)) := by
  let H := schurGrowthChainRead hμ hF
  change schurGrowthInterlaces (H.rows (a-(j+1))) (H.rows (a-j))
  by_cases hj : j<a
  · rw [show a-j=a-(j+1)+1 by omega]
    exact H.strips _
  · rw [show a-j=0 by omega,show a-(j+1)=0 by omega,H.start]
    intro i
    exact ⟨le_rfl,le_rfl⟩

/-- Apply the letter-prefix reading to a pair of tableaux. The
chains start at the common terminal shape and end at empty. -/
noncomputable def schurBoundariesOfTableauPair {n m L : ℕ}
    (P : SchurGrowthTableauPair n m L) : SchurPairedBoundaries n m :=
  { bottom := fun j => schurTableauPrefixRows P.2.2.val (m-j)
    right := fun i => schurTableauPrefixRows P.2.1.val (n-i)
    meet := by
      funext i
      rw [Nat.sub_zero,Nat.sub_zero]
      by_cases hi : i<L
      · exact (schurGrowthChainRead_end P.1.property P.2.2.property ⟨i,hi⟩).trans
          (schurGrowthChainRead_end P.1.property P.2.1.property ⟨i,hi⟩).symm
      · simp [schurTableauPrefixRows,hi]
    bottomStrip := schurGrowthTableauReverse_strip P.1.property P.2.2.property
    rightStrip := schurGrowthTableauReverse_strip P.1.property P.2.1.property
    bottomEmpty := by
      rw [Nat.sub_self]
      exact (schurGrowthChainRead P.1.property P.2.2.property).start
    rightEmpty := by
      rw [Nat.sub_self]
      exact (schurGrowthChainRead P.1.property P.2.1.property).start }

/-- If the retained row dimension covers the alphabets, the two
tableaux retain every cell of both boundary chains. -/
theorem schurBoundariesOfTableauPair_read_rows {n m L : ℕ}
    (hn : n≤L) (B : SchurPairedBoundaries n m) :
    schurBoundariesOfTableauPair (schurTableauPairOfBoundaries L B) = B := by
  apply SchurPairedBoundaries.ext
  · funext j
    let H : (fun i : Fin L => B.rowChain.rows n i.val)=
        (fun i : Fin L => B.colChain.rows m i.val) :=
      funext (fun i => (congrFun B.chain_ends i.val).symm)
    change schurTableauPrefixRows (B.colChain.tableau ∘ schurGrowthAlignCell H) (m-j) = B.bottom j
    rw [schurGrowthAlign_prefix_rows]
    apply schurGrowthReverseTableau_roundtrip B.bottom B.bottomStrip B.bottomEmpty
    intro t k hk
    have Z := B.colChain_support_rows (hn.trans hk) (m-t)
    by_cases ht : t≤m
    · change B.bottom (m-(m-t)) k=0 at Z
      rwa [show m-(m-t)=t by omega] at Z
    · have Ant : Antitone (fun q => B.bottom q k) :=
        antitone_nat_of_succ_le (fun q => (B.bottomStrip q k).2)
      have V := Ant (show m≤t by omega)
      change B.bottom t k ≤ B.bottom m k at V
      rw [B.bottomEmpty] at V
      exact Nat.eq_zero_of_le_zero V
  · funext i
    change schurTableauPrefixRows (B.rowChain.tableau (n:=L)) (n-i) = B.right i
    apply schurGrowthReverseTableau_roundtrip B.right B.rightStrip B.rightEmpty
    intro t k hk
    have Z := B.rowChain_support (hn.trans hk) (n-t)
    by_cases ht : t≤n
    · change B.right (n-(n-t)) k=0 at Z
      rwa [show n-(n-t)=t by omega] at Z
    · have Ant : Antitone (fun q => B.right q k) :=
        antitone_nat_of_succ_le (fun q => (B.rightStrip q k).2)
      have V := Ant (show n≤t by omega)
      change B.right t k ≤ B.right n k at V
      rw [B.rightEmpty] at V
      exact Nat.eq_zero_of_le_zero V

theorem schurBoundariesOfTableauPair_read {n m L : ℕ}
    (hn : n≤L) (_hm : m≤L) (B : SchurPairedBoundaries n m) :
    schurBoundariesOfTableauPair (schurTableauPairOfBoundaries L B) = B :=
  schurBoundariesOfTableauPair_read_rows hn B

#print axioms schurBoundariesOfTableauPair_read_rows

end Nuttall
