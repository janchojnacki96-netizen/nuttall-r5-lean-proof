import Nuttall.MomentSchurColumnTableau

namespace Nuttall

open scoped BigOperators

private def schurColumnSlot {n r : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    (j : Fin r) (i : Fin (schurColumnHeight μ j)) : SchurCell μ :=
  let p : Fin n := i.castLE (schurColumnHeight_le μ j)
  ⟨p,⟨j.val,(schurColumnHeight_mem_iff hμ j p).mpr i.isLt⟩⟩

private def schurReadColumnEmbedding {n r m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) (j : Fin r) :
    Fin (schurColumnHeight μ j) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i => F (schurColumnSlot hμ j i))
    (fun _ _ h => hF.2 _ _ rfl h)

private def schurReadColumn {n r m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) (j : Fin r) : Finset (Fin m) :=
  Finset.univ.map (schurReadColumnEmbedding hμ hF j).toEmbedding

private theorem schurReadColumn_card {n r m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) (j : Fin r) :
    (schurReadColumn hμ hF j).card=schurColumnHeight μ j := by
  simp only [schurReadColumn,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private theorem schurReadColumn_orderEmb {n r m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) (j : Fin r)
    (i : Fin (schurReadColumn hμ hF j).card) :
    (schurReadColumn hμ hF j).orderEmbOfFin rfl i =
      F (schurColumnSlot hμ j (i.cast (schurReadColumn_card hμ hF j))) := by
  let e := schurReadColumnEmbedding hμ hF j
  have E : e=(schurReadColumn hμ hF j).orderEmbOfFin (schurReadColumn_card hμ hF j) := by
    refine Finset.orderEmbOfFin_unique' _ ?_
    intro u
    exact Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩
  change _ = e _
  rw [E]
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl

/-- Convert an ordinary semistandard tableau to its ordered column
subsets. No choice or matching of weights is assumed. -/
def schurColumnTableauRead {n r m : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    {F : SchurCell μ → Fin m} (hF : SchurSemistandard μ F) :
    SchurColumnTableaux r m μ :=
  ⟨fun j => schurReadColumn hμ hF j, by
    constructor
    · exact schurReadColumn_card hμ hF
    · intro j k hjk
      have hh : schurColumnHeight μ k≤schurColumnHeight μ j := by
        unfold schurColumnHeight
        apply Finset.card_le_card
        intro i hi
        have H := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt hjk H⟩
      have hcard : (schurReadColumn hμ hF k).card≤(schurReadColumn hμ hF j).card := by
        simpa only [schurReadColumn_card] using hh
      refine schurColumnNoLater_of_orderEmbOfFin hcard ?_
      intro i
      rw [schurReadColumn_orderEmb,schurReadColumn_orderEmb]
      exact hF.1 _ _ (Fin.ext rfl) hjk⟩

/-- Reading then filling recovers the original letters. -/
theorem schurColumnTableauFill_read {n r m : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r) {F : SchurCell μ → Fin m}
    (hF : SchurSemistandard μ F) :
    schurColumnTableauFill hμ hwidth (schurColumnTableauRead (r:=r) hμ hF)=F := by
  funext p
  let j : Fin r := ⟨p.2.val,p.2.isLt.trans_le (hwidth p.1)⟩
  let k : Fin (schurColumnHeight μ j) :=
    ⟨p.1.val,(schurColumnHeight_mem_iff hμ j p.1).mp p.2.isLt⟩
  have hcard := schurReadColumn_card hμ hF j
  have E : (schurReadColumn hμ hF j).orderEmbOfFin hcard k =
      (schurReadColumn hμ hF j).orderEmbOfFin rfl (k.cast hcard.symm) :=
    (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).mpr rfl
  change (schurReadColumn hμ hF j).orderEmbOfFin hcard k=F p
  rw [E,schurReadColumn_orderEmb]
  rfl

/-- Filling from columns then reading recovers the original column sets. -/
theorem schurColumnTableauRead_fill {n r m : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r) (C : SchurColumnTableaux r m μ) :
    schurColumnTableauRead (r:=r) hμ (schurColumnTableauFill_semistandard hμ hwidth C)=C := by
  apply Subtype.ext
  funext j
  change Finset.univ.map (schurReadColumnEmbedding hμ
    (schurColumnTableauFill_semistandard hμ hwidth C) j).toEmbedding=C.val j
  have E : schurReadColumnEmbedding hμ (schurColumnTableauFill_semistandard hμ hwidth C) j =
      (C.val j).orderEmbOfFin (C.property.1 j) := by
    ext i
    rfl
  rw [E,Finset.map_orderEmbOfFin_univ]

/-- The order-statistic representation is equivalent to the usual
cell-wise semistandard definition. -/
def schurColumnTableauEquiv {n r m : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r) :
    {F : SchurCell μ → Fin m // SchurSemistandard μ F} ≃ SchurColumnTableaux r m μ where
  toFun F := schurColumnTableauRead hμ F.property
  invFun C := ⟨schurColumnTableauFill hμ hwidth C,schurColumnTableauFill_semistandard hμ hwidth C⟩
  left_inv F := Subtype.ext (schurColumnTableauFill_read hμ hwidth F.property)
  right_inv C := schurColumnTableauRead_fill hμ hwidth C

/-- The cells of a straight shape can be traversed column by column. -/
def schurCellColumnsEquiv {n r : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r) :
    SchurCell μ ≃ Σ j : Fin r, Fin (schurColumnHeight μ j) where
  toFun p :=
    let j : Fin r := ⟨p.2.val,p.2.isLt.trans_le (hwidth p.1)⟩
    ⟨j,⟨p.1.val,(schurColumnHeight_mem_iff hμ j p.1).mp p.2.isLt⟩⟩
  invFun v := schurColumnSlot hμ v.1 v.2
  left_inv p := by cases p; rfl
  right_inv v := by cases v; rfl

/-- A tableau monomial is the product of the letters in its column
sets, with no change of the alphabet variables. -/
theorem schurColumnTableauFill_weight {R : Type*} [CommMonoid R] {n r m : ℕ}
    {μ : Fin n → ℕ} (hμ : Antitone μ) (hwidth : ∀ i, μ i≤r)
    (C : SchurColumnTableaux r m μ) (x : Fin m → R) :
    (∏ p, x (schurColumnTableauFill hμ hwidth C p)) =
      ∏ j : Fin r, ∏ a ∈ C.val j, x a := by
  let e := schurCellColumnsEquiv hμ hwidth
  calc
    _ = ∏ v : (Σ j : Fin r, Fin (schurColumnHeight μ j)),
        x ((C.val v.1).orderEmbOfFin (C.property.1 v.1) v.2) :=
      Fintype.prod_equiv e _ _ (by intro p; rfl)
    _ = ∏ j : Fin r, ∏ i : Fin (schurColumnHeight μ j),
        x ((C.val j).orderEmbOfFin (C.property.1 j) i) :=
      Fintype.prod_sigma' (fun j (i : Fin (schurColumnHeight μ j)) =>
        x ((C.val j).orderEmbOfFin (C.property.1 j) i))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ (C.val j) (C.property.1 j)]
      rw [Finset.prod_map] <;> rfl

#print axioms schurColumnTableauFill_weight

#print axioms schurColumnTableauEquiv

#print axioms schurColumnTableauFill_read

end Nuttall
