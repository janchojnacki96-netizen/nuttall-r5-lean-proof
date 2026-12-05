import Nuttall.MomentSchurRectangleAlphabetCut

namespace Nuttall

open scoped BigOperators

/-- Left part of a tableau over two concatenated alphabets; its
shape is defined by the cells whose letters belong to the first. -/
def schurRectangleSplitLeft {n r a b : ℕ} (F : Fin n → Fin r → Fin (a+b))
    (hF : SchurRectangleSemistandard F) (p : SchurCell (schurRectangleCutShape F a)) : Fin a :=
  let j : Fin r := ⟨p.2.val,p.2.isLt.trans_le (schurRectangleCutShape_le_width F a p.1)⟩
  ⟨(F p.1 j).val,(schurRectangleCutShape_mem_iff hF a p.1 j).mpr p.2.isLt⟩

/-- Right part of the same tableau, as a skew filling. Its letters
are reindexed by subtracting the first alphabet's length. -/
def schurRectangleSplitRight {n r a b : ℕ} (F : Fin n → Fin r → Fin (a+b))
    (hF : SchurRectangleSemistandard F)
    (p : SchurSkewRectangleCell r (schurRectangleCutShape F a)) : Fin b :=
  let j := p.val.2
  let i := p.val.1
  have H : a≤(F i j).val := Nat.le_of_not_gt (fun h =>
    (not_lt_of_ge p.property) ((schurRectangleCutShape_mem_iff hF a i j).mp h))
  ⟨(F i j).val-a,by have B := (F i j).isLt; omega⟩

theorem schurRectangleSplitLeft_semistandard {n r a b : ℕ} (F : Fin n → Fin r → Fin (a+b))
    (hF : SchurRectangleSemistandard F) :
    SchurSemistandard (schurRectangleCutShape F a) (schurRectangleSplitLeft F hF) := by
  let col (p : SchurCell (schurRectangleCutShape F a)) : Fin r :=
    ⟨p.2.val,p.2.isLt.trans_le (schurRectangleCutShape_le_width F a p.1)⟩
  constructor
  · intro p q hr hc
    change (F p.1 (col p)).val≤(F q.1 (col q)).val
    rw [hr]
    exact hF.1 q.1 (show col p≤col q from hc)
  · intro p q hc hr
    change (F p.1 (col p)).val<(F q.1 (col q)).val
    rw [show col p=col q from Fin.ext hc]
    exact hF.2 (col q) hr

theorem schurRectangleSplitRight_semistandard {n r a b : ℕ} (F : Fin n → Fin r → Fin (a+b))
    (hF : SchurRectangleSemistandard F) :
    SchurSkewRectangleSemistandard (schurRectangleCutShape F a) (schurRectangleSplitRight F hF) := by
  have hA (p : SchurSkewRectangleCell r (schurRectangleCutShape F a)) :
      a≤(F p.val.1 p.val.2).val := Nat.le_of_not_gt (fun h =>
    (not_lt_of_ge p.property) ((schurRectangleCutShape_mem_iff hF a _ _).mp h))
  constructor
  · intro p q hr hc
    change (F p.val.1 p.val.2).val-a≤(F q.val.1 q.val.2).val-a
    rw [hr]
    exact Nat.sub_le_sub_right (show (F q.val.1 p.val.2).val≤(F q.val.1 q.val.2).val
      from hF.1 q.val.1 hc) _
  · intro p q hc hr
    change (F p.val.1 p.val.2).val-a<(F q.val.1 q.val.2).val-a
    have H := hA p
    have T : (F p.val.1 p.val.2).val<(F q.val.1 q.val.2).val := by
      rw [hc]
      exact hF.2 q.val.2 hr
    omega

/-- Merge a straight filling over the first alphabet with its skew
complement over the second alphabet. -/
def schurRectangleMerge {n r a b : ℕ} (μ : Fin n → ℕ)
    (P : SchurCell μ → Fin a) (Q : SchurSkewRectangleCell r μ → Fin b)
    (i : Fin n) (j : Fin r) : Fin (a+b) :=
  if h : j.val<μ i then Fin.castAdd b (P ⟨i,⟨j.val,h⟩⟩)
  else Fin.natAdd a (Q ⟨(i,j),Nat.le_of_not_gt h⟩)

theorem schurRectangleMerge_semistandard {n r a b : ℕ} {μ : Fin n → ℕ}
    (hμ : Antitone μ) {P : SchurCell μ → Fin a}
    {Q : SchurSkewRectangleCell r μ → Fin b}
    (hP : SchurSemistandard μ P) (hQ : SchurSkewRectangleSemistandard μ Q) :
    SchurRectangleSemistandard (schurRectangleMerge μ P Q) := by
  constructor
  · intro i j k hjk
    have H : j.val≤k.val := hjk
    by_cases hj : j.val < μ i <;> by_cases hk : k.val < μ i
    · simpa only [schurRectangleMerge, dif_pos hj, dif_pos hk] using
        (show Fin.castAdd b (P ⟨i,⟨j.val,hj⟩⟩) ≤ Fin.castAdd b (P ⟨i,⟨k.val,hk⟩⟩) from
          hP.1 _ _ rfl H)
    · simp only [schurRectangleMerge, dif_pos hj, dif_neg hk]
      change (P ⟨i,⟨j.val,hj⟩⟩).val ≤ a + (Q ⟨(i,k),Nat.le_of_not_gt hk⟩).val
      have T := (P ⟨i,⟨j.val,hj⟩⟩).isLt
      omega
    · omega
    · simp only [schurRectangleMerge, dif_neg hj, dif_neg hk]
      have h := hQ.1 ⟨(i,j),Nat.le_of_not_gt hj⟩ ⟨(i,k),Nat.le_of_not_gt hk⟩ rfl hjk
      have ch : (Q ⟨(i,j),Nat.le_of_not_gt hj⟩).val≤(Q ⟨(i,k),Nat.le_of_not_gt hk⟩).val := h
      exact Nat.add_le_add_left ch _
  · intro j i k hik
    have H := hμ hik.le
    by_cases hi : j.val < μ i <;> by_cases hk : j.val < μ k
    · simpa only [schurRectangleMerge, dif_pos hi, dif_pos hk] using
        (show Fin.castAdd b (P ⟨i,⟨j.val,hi⟩⟩) < Fin.castAdd b (P ⟨k,⟨j.val,hk⟩⟩) from
          hP.2 _ _ rfl hik)
    · simp only [schurRectangleMerge, dif_pos hi, dif_neg hk]
      change (P ⟨i,⟨j.val,hi⟩⟩).val < a + (Q ⟨(k,j),Nat.le_of_not_gt hk⟩).val
      have T := (P ⟨i,⟨j.val,hi⟩⟩).isLt
      omega
    · omega
    · simp only [schurRectangleMerge, dif_neg hi, dif_neg hk]
      have h := hQ.2 ⟨(i,j),Nat.le_of_not_gt hi⟩ ⟨(k,j),Nat.le_of_not_gt hk⟩ rfl hik
      have ch : (Q ⟨(i,j),Nat.le_of_not_gt hi⟩).val<(Q ⟨(k,j),Nat.le_of_not_gt hk⟩).val := h
      exact Nat.add_lt_add_left ch _

/-- Merging the two restrictions of a rectangle recovers each entry. -/
theorem schurRectangleMerge_split {n r a b : ℕ} (F : Fin n → Fin r → Fin (a+b))
    (hF : SchurRectangleSemistandard F) :
    schurRectangleMerge (schurRectangleCutShape F a)
      (schurRectangleSplitLeft F hF) (schurRectangleSplitRight F hF)=F := by
  funext i j
  apply Fin.ext
  unfold schurRectangleMerge
  split_ifs with h
  · rfl
  · have H : a≤(F i j).val := Nat.le_of_not_gt (fun ha =>
      h ((schurRectangleCutShape_mem_iff hF a i j).mp ha))
    change a+((F i j).val-a)=(F i j).val
    omega

/-- The measured first-alphabet shape of a merge is exactly the
specified partition, including rows of width zero or full width. -/
theorem schurRectangleCutShape_merge {n r a b : ℕ} (μ : Fin n → ℕ)
    (hwidth : ∀ i, μ i≤r) (P : SchurCell μ → Fin a)
    (Q : SchurSkewRectangleCell r μ → Fin b) :
    schurRectangleCutShape (schurRectangleMerge μ P Q) a=μ := by
  funext i
  have H (j : Fin r) : (schurRectangleMerge μ P Q i j).val<a ↔ j.val<μ i := by
    unfold schurRectangleMerge
    split_ifs with h
    · exact ⟨fun _ => h,fun _ => (P ⟨i,⟨j.val,h⟩⟩).isLt⟩
    · change a+(Q ⟨(i,j),Nat.le_of_not_gt h⟩).val<a ↔ j.val<μ i
      omega
  unfold schurRectangleCutShape schurRectangleCutRow
  have J : (Finset.univ.filter (fun j : Fin r => (schurRectangleMerge μ P Q i j).val<a)) =
      Finset.univ.filter (fun j : Fin r => j.val<μ i) :=
    Finset.filter_congr (fun j _ => H j)
  rw [J]
  by_cases hh : μ i<r
  · have E : (Finset.univ.filter (fun j : Fin r => j.val<μ i)) =
        Finset.Iio (⟨μ i,hh⟩ : Fin r) := by ext j; simp [Fin.lt_def]
    rw [E,Fin.card_Iio]
  · have hr : μ i=r := by have H := hwidth i; omega
    rw [hr, Finset.filter_true_of_mem (fun j _ => j.isLt), Finset.card_univ,Fintype.card_fin]

#print axioms schurRectangleMerge_split
#print axioms schurRectangleCutShape_merge

end Nuttall
