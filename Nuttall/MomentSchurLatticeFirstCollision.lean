import Nuttall.MomentSchurLatticeFamilyWeights
import Mathlib.Data.Finset.Max

namespace Nuttall

open scoped BigOperators Classical

def SchurFamilyHasCollision {m r n : ℕ} (F : SchurPathFamily m r n) : Prop :=
  ∃ t≤m, ∃ i j, schurFamilyCollision F t i j

noncomputable def schurFirstTime {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) : ℕ := Nat.find h

theorem schurFirstTime_spec {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) :
    schurFirstTime h≤m ∧ ∃ i j, schurFamilyCollision F (schurFirstTime h) i j :=
  Nat.find_spec h

private noncomputable def schurFirstLeftChoices {m r n : ℕ} (F : SchurPathFamily m r n) (t : ℕ) :
    Finset (Fin r) := Finset.univ.filter (fun i => ∃ j, schurFamilyCollision F t i j)

private theorem schurFirstLeftChoices_nonempty {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) :
    (schurFirstLeftChoices F (schurFirstTime h)).Nonempty := by
  obtain ⟨i,j,hij⟩ := (schurFirstTime_spec h).2
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hij⟩⟩

noncomputable def schurFirstLeft {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) : Fin r :=
  (schurFirstLeftChoices F (schurFirstTime h)).min' (schurFirstLeftChoices_nonempty h)

theorem schurFirstLeft_spec {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) :
    ∃ j, schurFamilyCollision F (schurFirstTime h) (schurFirstLeft h) j :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (schurFirstLeftChoices_nonempty h))).2

private noncomputable def schurFirstRightChoices {m r n : ℕ} (F : SchurPathFamily m r n)
    (t : ℕ) (i : Fin r) : Finset (Fin r) :=
  Finset.univ.filter (fun j => schurFamilyCollision F t i j)

private theorem schurFirstRightChoices_nonempty {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) :
    (schurFirstRightChoices F (schurFirstTime h) (schurFirstLeft h)).Nonempty := by
  obtain ⟨j,hj⟩ := schurFirstLeft_spec h
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩

noncomputable def schurFirstRight {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) : Fin r :=
  (schurFirstRightChoices F (schurFirstTime h) (schurFirstLeft h)).min' (schurFirstRightChoices_nonempty h)

theorem schurFirstCollision_spec {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F) :
    schurFamilyCollision F (schurFirstTime h) (schurFirstLeft h) (schurFirstRight h) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (schurFirstRightChoices_nonempty h))).2

/-- All eligibility tests at or before the first collision are stable
after the splice; in particular taking a minimum is deterministic. -/
theorem schurFirstTime_splice {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F)
    (h' : SchurFamilyHasCollision (schurFamilySplice F (schurFirstCollision_spec h))) :
    schurFirstTime h' = schurFirstTime h := by
  have Hle : schurFirstTime h'≤schurFirstTime h := Nat.find_min' h'
    ⟨(schurFirstTime_spec h).1,schurFirstLeft h,schurFirstRight h,
      schurFamilySplice_collision F (schurFirstCollision_spec h)⟩
  apply Nat.le_antisymm Hle
  obtain ⟨hm,i,j,hij⟩ := schurFirstTime_spec h'
  exact Nat.find_min' h ⟨hm,i,j,
    (schurFamilyCollision_splice_prefix F (schurFirstCollision_spec h) Hle i j).mp hij⟩

theorem schurFirstLeft_splice {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F)
    (h' : SchurFamilyHasCollision (schurFamilySplice F (schurFirstCollision_spec h))) :
    schurFirstLeft h'=schurFirstLeft h := by
  have E := schurFirstTime_splice h h'
  have H (i : Fin r) :
      i ∈ schurFirstLeftChoices (schurFamilySplice F (schurFirstCollision_spec h)) (schurFirstTime h') ↔
      i ∈ schurFirstLeftChoices F (schurFirstTime h) := by
    rw [E]
    simp only [schurFirstLeftChoices,Finset.mem_filter,Finset.mem_univ,true_and,
      schurFamilyCollision_splice_prefix F (schurFirstCollision_spec h) le_rfl]
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
  · exact (H _).mpr (Finset.min'_mem _ (schurFirstLeftChoices_nonempty h))
  · exact (H _).mp (Finset.min'_mem _ (schurFirstLeftChoices_nonempty h'))

theorem schurFirstRight_splice {m r n : ℕ} {F : SchurPathFamily m r n}
    (h : SchurFamilyHasCollision F)
    (h' : SchurFamilyHasCollision (schurFamilySplice F (schurFirstCollision_spec h))) :
    schurFirstRight h'=schurFirstRight h := by
  have E := schurFirstTime_splice h h'
  have I := schurFirstLeft_splice h h'
  have H (j : Fin r) :
      j ∈ schurFirstRightChoices (schurFamilySplice F (schurFirstCollision_spec h))
        (schurFirstTime h') (schurFirstLeft h') ↔
      j ∈ schurFirstRightChoices F (schurFirstTime h) (schurFirstLeft h) := by
    rw [E,I]
    simp only [schurFirstRightChoices,Finset.mem_filter,Finset.mem_univ,true_and,
      schurFamilyCollision_splice_prefix F (schurFirstCollision_spec h) le_rfl]
  refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
  · exact (H _).mpr (Finset.min'_mem _ (schurFirstRightChoices_nonempty h))
  · exact (H _).mp (Finset.min'_mem _ (schurFirstRightChoices_nonempty h'))

abbrev SchurCollidingFamilies (m r n : ℕ) :=
  {F : SchurPathFamily m r n // SchurFamilyHasCollision F}

noncomputable def schurFirstCollisionSplice {m r n : ℕ} (F : SchurCollidingFamilies m r n) :
    SchurCollidingFamilies m r n :=
  ⟨schurFamilySplice F.val (schurFirstCollision_spec F.property),
    ⟨schurFirstTime F.property,(schurFirstTime_spec F.property).1,
      schurFirstLeft F.property,schurFirstRight F.property,
      schurFamilySplice_collision F.val (schurFirstCollision_spec F.property)⟩⟩

private theorem schurFamilySplice_congr_indices {m r n : ℕ} (F : SchurPathFamily m r n)
    {t s : ℕ} {i j p q : Fin r}
    (h : schurFamilyCollision F t i j) (h' : schurFamilyCollision F s p q)
    (ht : t=s) (hi : i=p) (hj : j=q) : schurFamilySplice F h=schurFamilySplice F h' := by
  subst s
  subst p
  subst q
  rfl

theorem schurFirstCollisionSplice_involutive {m r n : ℕ} :
    Function.Involutive (@schurFirstCollisionSplice m r n) := by
  intro F
  let G := schurFirstCollisionSplice F
  have HT := schurFirstTime_splice F.property G.property
  have HI := schurFirstLeft_splice F.property G.property
  have HJ := schurFirstRight_splice F.property G.property
  apply Subtype.ext
  change schurFamilySplice G.val (schurFirstCollision_spec G.property)=F.val
  refine (schurFamilySplice_congr_indices G.val _ (schurFamilySplice_collision F.val
    (schurFirstCollision_spec F.property)) HT HI HJ).trans ?_
  exact schurFamilySplice_involution F.val (schurFirstCollision_spec F.property)

#print axioms schurFirstCollisionSplice_involutive

end Nuttall
