import Nuttall.MomentSchurLatticePaths

namespace Nuttall

open scoped BigOperators

def schurPathSuffix {m : ℕ} (S : Finset (Fin m)) (t : ℕ) : Finset (Fin m) :=
  S.filter (fun i => t≤i.val)

/-- At time t, take the past of S and future of T. -/
def schurPathSplice {m : ℕ} (S T : Finset (Fin m)) (t : ℕ) : Finset (Fin m) :=
  schurPathPrefix S t ∪ schurPathSuffix T t

theorem schurPathPrefix_splice {m : ℕ} (S T : Finset (Fin m)) {s t : ℕ} (h : s≤t) :
    schurPathPrefix (schurPathSplice S T t) s=schurPathPrefix S s := by
  ext i
  simp only [schurPathPrefix,schurPathSplice,schurPathSuffix,
    Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨H,hi⟩
    rcases H with H|H
    · exact ⟨H.1,hi⟩
    · omega
  · intro H
    exact ⟨Or.inl ⟨H.1,H.2.trans_le h⟩,H.2⟩

theorem schurPathSuffix_splice {m : ℕ} (S T : Finset (Fin m)) (t : ℕ) :
    schurPathSuffix (schurPathSplice S T t) t=schurPathSuffix T t := by
  ext i
  simp only [schurPathPrefix,schurPathSplice,schurPathSuffix,
    Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨H,hi⟩
    rcases H with H|H
    · omega
    · exact H
  · intro H
    exact ⟨Or.inr H,H.2⟩

theorem schurPathSplice_self {m : ℕ} (S : Finset (Fin m)) (t : ℕ) :
    schurPathSplice S S t = S := by
  ext i
  simp only [schurPathSplice,schurPathPrefix,schurPathSuffix,Finset.mem_filter,Finset.mem_union]
  by_cases hi : i ∈ S
  · simp only [hi,true_and,iff_true]
    exact lt_or_ge i.val t
  · simp [hi]

theorem schurPathSplice_involution {m : ℕ} (S T : Finset (Fin m)) (t : ℕ) :
    schurPathSplice (schurPathSplice S T t) (schurPathSplice T S t) t=S := by
  change schurPathPrefix (schurPathSplice S T t) t ∪
    schurPathSuffix (schurPathSplice T S t) t=S
  rw [schurPathPrefix_splice S T le_rfl,schurPathSuffix_splice]
  exact schurPathSplice_self S t

theorem schurPathHeight_splice_at_or_before {m : ℕ} (u : ℕ) (S T : Finset (Fin m))
    {s t : ℕ} (h : s≤t) :
    schurPathHeight u (schurPathSplice S T t) s=schurPathHeight u S s := by
  simp only [schurPathHeight,schurPathPrefix_splice S T h]

private theorem schurPathPrefix_suffix_disjoint {m : ℕ} (S T : Finset (Fin m)) (t : ℕ) :
    Disjoint (schurPathPrefix S t) (schurPathSuffix T t) := by
  refine Finset.disjoint_left.mpr ?_
  intro i h₁ h₂
  exact (not_lt_of_ge (Finset.mem_filter.mp h₂).2) (Finset.mem_filter.mp h₁).2

private theorem schurPathSplice_card {m : ℕ} (S T : Finset (Fin m)) (t : ℕ) :
    (schurPathSplice S T t).card=(schurPathPrefix S t).card+(schurPathSuffix T t).card :=
  Finset.card_union_of_disjoint (schurPathPrefix_suffix_disjoint S T t)

/-- When the paths meet at t, their exchanged tails exchange their
endpoints, while leaving both prefixes unchanged. -/
theorem schurPathHeight_splice_end {m : ℕ} {u v : ℕ} (S T : Finset (Fin m))
    {t : ℕ} (h : schurPathHeight u S t=schurPathHeight v T t) :
    schurPathHeight u (schurPathSplice S T t) m=schurPathHeight v T m := by
  have H := schurPathSplice_card T T t
  rw [schurPathSplice_self] at H
  simp only [schurPathHeight_end,schurPathSplice_card]
  unfold schurPathHeight at h
  omega

/-- Exchanging the tails conserves the total monomial exactly. -/
theorem schurPathSplice_weight {R : Type*} [CommMonoid R] {m : ℕ} (x : Fin m → R)
    (S T : Finset (Fin m)) (t : ℕ) :
    schurPathWeight x (schurPathSplice S T t) * schurPathWeight x (schurPathSplice T S t) =
      schurPathWeight x S * schurPathWeight x T := by
  have HS : schurPathWeight x S =
      schurPathWeight x (schurPathPrefix S t)*schurPathWeight x (schurPathSuffix S t) := by
    conv_lhs => rw [← schurPathSplice_self S t]
    exact Finset.prod_union (schurPathPrefix_suffix_disjoint S S t)
  have HT : schurPathWeight x T =
      schurPathWeight x (schurPathPrefix T t)*schurPathWeight x (schurPathSuffix T t) := by
    conv_lhs => rw [← schurPathSplice_self T t]
    exact Finset.prod_union (schurPathPrefix_suffix_disjoint T T t)
  conv_rhs => rw [HS, HT]
  unfold schurPathWeight schurPathSplice
  rw [Finset.prod_union (schurPathPrefix_suffix_disjoint S T t),
      Finset.prod_union (schurPathPrefix_suffix_disjoint T S t)]
  ac_rfl

#print axioms schurPathHeight_splice_end
#print axioms schurPathSplice_weight

end Nuttall
