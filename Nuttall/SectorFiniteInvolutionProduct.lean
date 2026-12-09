import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

namespace Nuttall

open scoped BigOperators

/-- A finite family closed under an involution can be grouped into
fixed points and pairs. The real key chooses exactly one point of
each pair; no order is imposed on the resulting product. -/
theorem prod_finset_eq_fixed_mul_paired
    {α β K : Type*} [DecidableEq α] [CommMonoid β] [LinearOrder K]
    (S : Finset α) (σ : α → α) (hσ : Function.Involutive σ)
    (key : α → K) (f : α → β)
    (hclosed : ∀ a ∈ S, σ a ∈ S)
    (hfixed : ∀ a ∈ S, key a = key (σ a) → σ a = a) :
    (∏ a ∈ S, f a) =
      (∏ a ∈ S.filter (fun a => σ a = a), f a) *
      (∏ a ∈ S.filter (fun a => key a < key (σ a)), (f a * f (σ a))) := by
  classical
  let L := S.filter (fun a => key a < key (σ a))
  let R := S.filter (fun a => key (σ a) < key a)
  let F := S.filter (fun a => σ a = a)
  have he : L.image σ = R := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hbS,hbK⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hclosed b hbS,by simpa only [hσ b] using hbK⟩
    · intro ha
      obtain ⟨haS,haK⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨σ a,Finset.mem_filter.mpr
        ⟨hclosed a haS,by simpa only [hσ a] using haK⟩,hσ a⟩
  have hdLR : Disjoint L R := by
    refine Finset.disjoint_left.mpr ?_
    intro a hL hR
    exact (lt_asymm (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2)
  have hdF : Disjoint F (L ∪ R) := by
    refine Finset.disjoint_left.mpr ?_
    intro a hF hU
    have H := (Finset.mem_filter.mp hF).2
    rcases Finset.mem_union.mp hU with hL | hR
    · exact (lt_irrefl (key a)) (by simpa only [H] using (Finset.mem_filter.mp hL).2)
    · exact (lt_irrefl (key a)) (by simpa only [H] using (Finset.mem_filter.mp hR).2)
  have hu : F ∪ (L ∪ R) = S := by
    ext a
    simp only [Finset.mem_union,L,R,F,Finset.mem_filter]
    constructor
    · rintro (h|h|h) <;> exact h.1
    · intro ha
      rcases lt_trichotomy (key a) (key (σ a)) with h|h|h
      · exact Or.inr (Or.inl ⟨ha,h⟩)
      · exact Or.inl ⟨ha,hfixed a ha h⟩
      · exact Or.inr (Or.inr ⟨ha,h⟩)
  change _ = (∏ a ∈ F,f a) * (∏ a ∈ L,f a * f (σ a))
  conv_lhs => rw [← hu,Finset.prod_union hdF,Finset.prod_union hdLR]
  have hprod : (∏ a ∈ R,f a) = ∏ a ∈ L,f (σ a) := by
    rw [← he,Finset.prod_image]
    intro a _ b _ hab
    exact hσ.injective hab
  rw [hprod,Finset.prod_mul_distrib]

#print axioms prod_finset_eq_fixed_mul_paired

end Nuttall
