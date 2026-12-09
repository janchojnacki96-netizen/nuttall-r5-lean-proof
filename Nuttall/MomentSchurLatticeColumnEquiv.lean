import Nuttall.MomentSchurLatticeCancellation
import Nuttall.MomentSchurColumnTableau

namespace Nuttall

open scoped BigOperators Classical

private theorem schurColumnHeight_rectangle (n r : ℕ) (j : Fin r) :
    schurColumnHeight (fun _ : Fin n => r) j=n := by
  unfold schurColumnHeight
  rw [Finset.filter_true_of_mem (fun _ _ => j.isLt),Finset.card_univ,Fintype.card_fin]

private theorem schurPathPrefix_succ_eq_colCount {m : ℕ} (S : Finset (Fin m)) (x : Fin m) :
    (schurPathPrefix S (x.val+1)).card=schurColumnPrefixCount S x := by
  unfold schurPathPrefix schurColumnPrefixCount
  congr 1

private theorem schurNoncolliding_perm_eq_one {m r n : ℕ}
    (F : SchurNoncollidingFamilies m r n) : F.val.val.1=1 :=
  schurFamily_perm_eq_one_of_no_collision F.val
    (fun t ht i j h => F.property ⟨t,ht,i,j,h⟩)

private theorem schurNoncolliding_adjacent_dominance {m r n : ℕ}
    (F : SchurNoncollidingFamilies m r n) {i j : Fin r} (hij : j.val=i.val+1) :
    SchurColumnNoLater (F.val.val.2 i) (F.val.val.2 j) := by
  intro x
  have hS : schurPathSource i=schurPathSource j+1 := by
    have H := j.isLt
    unfold schurPathSource
    omega
  have H := schurPathHeight_lt_of_no_collision
    (show schurPathSource j<schurPathSource i by omega)
    (F.val.val.2 j) (F.val.val.2 i) (t:=x.val+1)
    (fun s hs h => F.property ⟨s,hs.trans (Nat.lt_iff_add_one_le.mp x.isLt),i,j,
      ⟨(show i.val<j.val by omega),h.symm⟩⟩)
  unfold schurPathHeight at H
  rw [schurPathPrefix_succ_eq_colCount,schurPathPrefix_succ_eq_colCount] at H
  omega

private theorem schurNoncolliding_dominance {m r n : ℕ}
    (F : SchurNoncollidingFamilies m r n) (i j : Fin r) (hij : i≤j) :
    SchurColumnNoLater (F.val.val.2 i) (F.val.val.2 j) := by
  have H (d : ℕ) : ∀ i j : Fin r, j.val=i.val+d →
      SchurColumnNoLater (F.val.val.2 i) (F.val.val.2 j) := by
    induction d with
    | zero =>
      intro i j h
      have E : j=i := Fin.ext (by simpa using h)
      subst j
      exact fun _ => le_rfl
    | succ d ih =>
      intro i j h
      let k : Fin r := ⟨i.val+1,by have H := j.isLt; omega⟩
      have h₁ := schurNoncolliding_adjacent_dominance F (i:=i) (j:=k) (show k.val=i.val+1 from rfl)
      have h₂ := ih k j (by change j.val=i.val+1+d; omega)
      exact fun x => (h₂ x).trans (h₁ x)
  exact H (j.val-i.val) i j (by have H : i.val≤j.val := hij; omega)

/-- Read the up-step sets of a noncolliding family as the columns
of an ordinary rectangular semistandard tableau. -/
def schurNoncolliding_to_columns {m r n : ℕ} (F : SchurNoncollidingFamilies m r n) :
    SchurColumnTableaux r m (fun _ : Fin n => r) :=
  ⟨F.val.val.2, by
    constructor
    · intro i
      rw [schurColumnHeight_rectangle]
      have H := F.val.property i
      rw [schurNoncolliding_perm_eq_one F,schurPathHeight_end] at H
      change schurPathSource i+(F.val.val.2 i).card=schurPathSource i+n at H
      omega
    · exact schurNoncolliding_dominance F⟩

/-- Column dominance conversely forces strict path heights at every
time, including time zero and the endpoint. -/
def schurNoncolliding_of_columns {m r n : ℕ}
    (C : SchurColumnTableaux r m (fun _ : Fin n => r)) :
    SchurNoncollidingFamilies m r n := by
  let F : SchurPathFamily m r n := ⟨(1,C.val),by
    intro i
    change schurPathHeight (schurPathSource i) (C.val i) m=schurPathSource i+n
    rw [schurPathHeight_end,C.property.1,schurColumnHeight_rectangle]⟩
  refine ⟨F,?_⟩
  rintro ⟨t,ht,i,j,hij,H⟩
  have hS : schurPathSource j<schurPathSource i := by
    have Hi := i.isLt
    have Hj := j.isLt
    have Hij : i.val<j.val := hij
    unfold schurPathSource
    omega
  have Hcard : (schurPathPrefix (C.val j) t).card≤(schurPathPrefix (C.val i) t).card := by
    cases t with
    | zero => simp [schurPathPrefix]
    | succ t =>
      let x : Fin m := ⟨t,by omega⟩
      exact (schurPathPrefix_succ_eq_colCount (C.val j) x).trans_le
        ((C.property.2 i j hij.le x).trans (schurPathPrefix_succ_eq_colCount (C.val i) x).ge)
  change schurPathSource i+(schurPathPrefix (C.val i) t).card =
    schurPathSource j+(schurPathPrefix (C.val j) t).card at H
  omega

def schurNoncolliding_columns_equiv (m r n : ℕ) :
    SchurNoncollidingFamilies m r n ≃ SchurColumnTableaux r m (fun _ : Fin n => r) where
  toFun := schurNoncolliding_to_columns
  invFun := schurNoncolliding_of_columns
  left_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (schurNoncolliding_perm_eq_one F).symm rfl
  right_inv C := by
    apply Subtype.ext
    rfl

#print axioms schurNoncolliding_columns_equiv

end Nuttall
