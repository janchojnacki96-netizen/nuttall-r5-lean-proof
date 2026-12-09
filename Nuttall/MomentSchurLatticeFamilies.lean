import Nuttall.MomentSchurLatticeTailSwap
import Mathlib.GroupTheory.Perm.Sign

namespace Nuttall

open scoped BigOperators

/-- Sources are ordered from highest to lowest, so the elementary
matrix entries in the path proof are transposed. -/
def schurPathSource {r : ℕ} (i : Fin r) : ℕ := r-1-i.val

abbrev SchurPathFamily (m r n : ℕ) :=
  {p : Equiv.Perm (Fin r) × (Fin r → Finset (Fin m)) //
    ∀ i, schurPathHeight (schurPathSource i) (p.2 i) m =
      schurPathSource (p.1 i)+n}

def schurFamilyHeight {m r n : ℕ} (F : SchurPathFamily m r n) (i : Fin r) (t : ℕ) : ℕ :=
  schurPathHeight (schurPathSource i) (F.val.2 i) t

def schurFamilyCollision {m r n : ℕ} (F : SchurPathFamily m r n)
    (t : ℕ) (i j : Fin r) : Prop :=
  i<j ∧ schurFamilyHeight F i t=schurFamilyHeight F j t

private def schurFamilySpliceSteps {m r n : ℕ} (F : SchurPathFamily m r n)
    (t : ℕ) (i j k : Fin r) : Finset (Fin m) :=
  if k=i then schurPathSplice (F.val.2 i) (F.val.2 j) t
  else if k=j then schurPathSplice (F.val.2 j) (F.val.2 i) t
  else F.val.2 k

/-- Exchange tails at a specified collision and transpose the two
destinations. Endpoints remain valid for every path. -/
def schurFamilySplice {m r n : ℕ} (F : SchurPathFamily m r n)
    {t : ℕ} {i j : Fin r} (h : schurFamilyCollision F t i j) :
    SchurPathFamily m r n :=
  ⟨(F.val.1 * Equiv.swap i j,schurFamilySpliceSteps F t i j),by
    intro k
    change schurPathHeight (schurPathSource k) (schurFamilySpliceSteps F t i j k) m =
      schurPathSource (F.val.1 (Equiv.swap i j k))+n
    by_cases ki : k=i
    · subst k
      simp only [schurFamilySpliceSteps,if_pos rfl,Equiv.swap_apply_left]
      exact (schurPathHeight_splice_end (F.val.2 i) (F.val.2 j) h.2).trans (F.property j)
    · by_cases kj : k=j
      · subst k
        simp only [schurFamilySpliceSteps,if_neg ki,if_pos rfl,Equiv.swap_apply_right]
        exact (schurPathHeight_splice_end (F.val.2 j) (F.val.2 i) h.2.symm).trans (F.property i)
      · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
        simpa only [schurFamilySpliceSteps,if_neg ki,if_neg kj] using F.property k⟩

theorem schurFamilyHeight_splice_prefix {m r n : ℕ} (F : SchurPathFamily m r n)
    {t s : ℕ} {i j : Fin r} (h : schurFamilyCollision F t i j) (hs : s≤t) (k : Fin r) :
    schurFamilyHeight (schurFamilySplice F h) k s=schurFamilyHeight F k s := by
  change schurPathHeight (schurPathSource k) (schurFamilySpliceSteps F t i j k) s=_
  by_cases ki : k=i
  · subst k
    simp only [schurFamilySpliceSteps,if_pos rfl,schurFamilyHeight]
    exact schurPathHeight_splice_at_or_before _ _ _ hs
  · by_cases kj : k=j
    · subst k
      simp only [schurFamilySpliceSteps,if_neg ki,if_pos rfl,schurFamilyHeight]
      exact schurPathHeight_splice_at_or_before _ _ _ hs
    · simp [schurFamilySpliceSteps,ki,kj,schurFamilyHeight]

theorem schurFamilyCollision_splice_prefix {m r n : ℕ} (F : SchurPathFamily m r n)
    {t s : ℕ} {i j : Fin r} (h : schurFamilyCollision F t i j) (hs : s≤t) (p q : Fin r) :
    schurFamilyCollision (schurFamilySplice F h) s p q ↔ schurFamilyCollision F s p q := by
  unfold schurFamilyCollision
  rw [schurFamilyHeight_splice_prefix F h hs p,schurFamilyHeight_splice_prefix F h hs q]

theorem schurFamilySplice_collision {m r n : ℕ} (F : SchurPathFamily m r n)
    {t : ℕ} {i j : Fin r} (h : schurFamilyCollision F t i j) :
    schurFamilyCollision (schurFamilySplice F h) t i j :=
  (schurFamilyCollision_splice_prefix F h le_rfl i j).mpr h

/-- A second splice at the same indices restores both the paths and
the sink permutation. The proof does not depend on collision selection. -/
theorem schurFamilySplice_involution {m r n : ℕ} (F : SchurPathFamily m r n)
    {t : ℕ} {i j : Fin r} (h : schurFamilyCollision F t i j) :
    schurFamilySplice (schurFamilySplice F h) (schurFamilySplice_collision F h)=F := by
  apply Subtype.ext
  apply Prod.ext
  · change (F.val.1*Equiv.swap i j)*Equiv.swap i j=F.val.1
    rw [mul_assoc,Equiv.swap_mul_self,mul_one]
  · funext k
    change schurFamilySpliceSteps (schurFamilySplice F h) t i j k=F.val.2 k
    by_cases ki : k=i
    · subst k
      simp only [schurFamilySpliceSteps,schurFamilySplice,if_pos rfl,if_neg h.1.ne.symm]
      exact schurPathSplice_involution _ _ t
    · by_cases kj : k=j
      · subst k
        simp only [schurFamilySpliceSteps,schurFamilySplice,if_neg ki,if_pos rfl]
        exact schurPathSplice_involution _ _ t
      · simp [schurFamilySpliceSteps,ki,kj,schurFamilySplice]

/-- Every collision-free family has identity endpoint permutation.
A unit-height path cannot pass another without an equal height. -/
theorem schurFamily_perm_eq_one_of_no_collision {m r n : ℕ} (F : SchurPathFamily m r n)
    (hno : ∀ t≤m, ∀ i j, ¬schurFamilyCollision F t i j) :
    F.val.1=1 := by
  have H : StrictMono F.val.1 := by
    intro i j hij
    have Hsource : schurPathSource j<schurPathSource i := by
      have hi := i.isLt
      have hj := j.isLt
      have Hij : i.val<j.val := hij
      unfold schurPathSource
      omega
    have Hlt := schurPathHeight_lt_of_no_collision Hsource (F.val.2 j) (F.val.2 i)
      (fun t ht he => hno t ht i j ⟨hij,he.symm⟩)
    rw [F.property j,F.property i] at Hlt
    have hi := (F.val.1 i).isLt
    have hj := (F.val.1 j).isLt
    unfold schurPathSource at Hlt
    change (F.val.1 i).val<(F.val.1 j).val
    omega
  have E : F.val.1.toFun = id :=
    (H.range_inj_of_wellFoundedLT strictMono_id).mp
      ((Set.range_eq_univ.mpr F.val.1.surjective).trans Set.range_id.symm)
  apply Equiv.ext
  intro i
  change F.val.1.toFun i = id i
  exact congrFun E i

#print axioms schurFamilySplice_involution
#print axioms schurFamily_perm_eq_one_of_no_collision

end Nuttall
