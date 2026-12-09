import Nuttall.MomentSchurRectangleSplit
import Mathlib.Data.Fintype.Pi

namespace Nuttall

open scoped BigOperators

/-- Partitions inside a finite rectangle have finitely many possible
row-length tuples, with no arbitrary witness bound on their size. -/
abbrev SchurRectanglePartition (n r : ℕ) := {μ : Fin n → Fin (r+1) // Antitone μ}

noncomputable instance schurRectanglePartitionFintype (n r : ℕ) :
    Fintype (SchurRectanglePartition n r) := by
  classical
  exact Subtype.fintype _


def schurPartitionShape {n r : ℕ} (μ : SchurRectanglePartition n r) (i : Fin n) : ℕ :=
  (μ.val i).val

theorem schurPartitionShape_width {n r : ℕ} (μ : SchurRectanglePartition n r) (i : Fin n) :
    schurPartitionShape μ i≤r :=
  Nat.le_of_lt_succ (μ.val i).isLt

theorem schurPartitionShape_antitone {n r : ℕ} (μ : SchurRectanglePartition n r) :
    Antitone (schurPartitionShape μ) := fun _ _ h => μ.property h

private theorem schurPartitionShape_injective {n r : ℕ} :
    Function.Injective (@schurPartitionShape n r) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun h i)

abbrev SchurRectangleFillings (n r m : ℕ) :=
  {F : Fin n → Fin r → Fin m // SchurRectangleSemistandard F}

noncomputable instance schurRectangleFillingsFintype (n r m : ℕ) :
    Fintype (SchurRectangleFillings n r m) := by
  classical
  exact Subtype.fintype _


abbrev SchurRectangleSplits (n r a b : ℕ) :=
  Σ μ : SchurRectanglePartition n r,
    {P : SchurCell (schurPartitionShape μ) → Fin a // SchurSemistandard (schurPartitionShape μ) P} ×
    {Q : SchurSkewRectangleCell r (schurPartitionShape μ) → Fin b //
      SchurSkewRectangleSemistandard (schurPartitionShape μ) Q}

/-- Merge semistandard fillings belonging to the two alphabets. -/
def schurRectangleMergeSplit {n r a b : ℕ} (s : SchurRectangleSplits n r a b) :
    SchurRectangleFillings n r (a+b) :=
  ⟨schurRectangleMerge (schurPartitionShape s.1) s.2.1.val s.2.2.val,
    schurRectangleMerge_semistandard (schurPartitionShape_antitone s.1)
      s.2.1.property s.2.2.property⟩

private theorem schurRectangleMergeSplit_injective {n r a b : ℕ} :
    Function.Injective (@schurRectangleMergeSplit n r a b) := by
  intro s t h
  rcases s with ⟨μ,P,Q⟩
  rcases t with ⟨ν,P',Q'⟩
  have H := congrArg Subtype.val h
  change schurRectangleMerge (schurPartitionShape μ) P.val Q.val =
    schurRectangleMerge (schurPartitionShape ν) P'.val Q'.val at H
  have J := congrArg (fun F : Fin n → Fin r → Fin (a+b) => schurRectangleCutShape F a) H
  rw [schurRectangleCutShape_merge _ (schurPartitionShape_width μ),
    schurRectangleCutShape_merge _ (schurPartitionShape_width ν)] at J
  obtain rfl : μ=ν := schurPartitionShape_injective J
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    funext p
    let j : Fin r := ⟨p.2.val,p.2.isLt.trans_le (schurPartitionShape_width μ p.1)⟩
    have H' := congrFun (congrFun H p.1) j
    have hp : j.val<schurPartitionShape μ p.1 := p.2.isLt
    simp only [schurRectangleMerge,dif_pos hp] at H'
    apply Fin.ext
    exact congrArg (fun u : Fin (a+b) => u.val) H'
  · apply Subtype.ext
    funext p
    have H' := congrFun (congrFun H p.val.1) p.val.2
    have hp : ¬p.val.2.val<schurPartitionShape μ p.val.1 := not_lt_of_ge p.property
    simp only [schurRectangleMerge,dif_neg hp,Fin.natAdd] at H'
    have h' := congrArg (fun u : Fin (a+b) => u.val) H'
    apply Fin.ext
    apply Nat.add_left_cancel (n:=a)
    exact h'

private theorem schurRectangleMergeSplit_surjective {n r a b : ℕ} :
    Function.Surjective (@schurRectangleMergeSplit n r a b) := by
  intro F
  let μ : SchurRectanglePartition n r :=
    ⟨fun i => ⟨schurRectangleCutShape F.val a i,
        Nat.lt_succ_of_le (schurRectangleCutShape_le_width F.val a i)⟩,
      schurRectangleCutShape_antitone F.property a⟩
  let P := schurRectangleSplitLeft F.val F.property
  let Q := schurRectangleSplitRight F.val F.property
  refine ⟨⟨μ,⟨P,schurRectangleSplitLeft_semistandard F.val F.property⟩,
    ⟨Q,schurRectangleSplitRight_semistandard F.val F.property⟩⟩,?_⟩
  exact Subtype.ext (schurRectangleMerge_split F.val F.property)

/-- Bijection used for Schur branching on a rectangle, including empty
alphabets and empty rectangles. -/
noncomputable def schurRectangleMergeEquiv {n r a b : ℕ} :
    SchurRectangleSplits n r a b ≃ SchurRectangleFillings n r (a+b) :=
  Equiv.ofBijective schurRectangleMergeSplit
    ⟨schurRectangleMergeSplit_injective,schurRectangleMergeSplit_surjective⟩

#print axioms schurRectangleMergeEquiv

end Nuttall
