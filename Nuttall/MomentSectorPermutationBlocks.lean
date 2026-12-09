import Mathlib.Order.Interval.Finset.Fin

namespace Nuttall

open Finset

/-- An equivalence preserves the number of indices in an initial interval
if it preserves membership across that cut. -/
private theorem sector_perm_Iio_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : ∀ k, k < i ↔ σ k < j) : i = j := by
  have Hmap : (Iio i).map σ.toEmbedding = Iio j := by
    ext x
    simp only [mem_map, mem_Iio, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (h k).mp hk
    · intro hx
      refine ⟨σ.symm x, (h _).mpr ?_, σ.apply_symm_apply x⟩
      simpa only [σ.apply_symm_apply] using hx
  have H := congrArg Finset.card Hmap
  simpa only [card_map, Fin.card_Iio, Fin.ext_iff] using H

/-- If a permutation raises an index, some later index forms an
inversion with it; this is a finite cardinality argument. -/
theorem sector_perm_inversion_of_raise {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hi : i < σ i) : ∃ j, i < j ∧ σ j < σ i := by
  by_contra! h
  have H : (Ioi i).card ≤ (Ioi (σ i)).card := by
    refine card_le_card_of_injOn σ ?_ σ.injective.injOn
    intro k hk
    have hik : i < k := mem_Ioi.mp hk
    exact mem_Ioi.mpr ((h k hik).lt_of_ne (by
      intro he
      exact hik.ne (σ.injective he)))
  simp only [Fin.card_Ioi] at H
  have H₁ : i.val < (σ i).val := hi
  have H₂ := (σ i).isLt
  have H₃ := i.isLt
  omega

/-- If a permutation lowers an index, some earlier index forms an
inversion with it. -/
theorem sector_perm_inversion_of_lower {n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hi : σ i < i) : ∃ j, j < i ∧ σ i < σ j := by
  by_contra! h
  have H : (Iio i).card ≤ (Iio (σ i)).card := by
    refine card_le_card_of_injOn σ ?_ σ.injective.injOn
    intro k hk
    have hki : k < i := mem_Iio.mp hk
    exact mem_Iio.mpr ((h k hki).lt_of_ne (by
      intro he
      exact hki.ne (σ.injective he)))
  rw [Fin.card_Iio, Fin.card_Iio] at H
  exact Nat.not_le_of_lt hi H

/-- With only adjacent inversions, an inverted pair must swap its own
positions. Adjacency in the image makes the second equality immediate
once the cut preceding the pair is identified. -/
theorem sector_perm_inversion_is_swap {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hclose : ∀ {i j : Fin n}, i < j → σ j < σ i →
      j.val = i.val+1 ∧ (σ i).val = (σ j).val+1)
    {i j : Fin n} (hij : i < j) (hji : σ j < σ i) :
    σ i = j ∧ σ j = i := by
  obtain ⟨hpos,himg⟩ := hclose hij hji
  have hj : σ j = i := (sector_perm_Iio_eq σ i (σ j) (by
    intro k
    constructor
    · intro hki
      by_contra! H
      have hk : σ j < σ k := H.lt_of_ne (by
        intro he
        exact (hki.trans hij).ne (σ.injective he.symm))
      have K := (hclose (hki.trans hij) hk).1
      have V : k.val<i.val := hki
      omega
    · intro hk
      by_contra! H
      rcases H.eq_or_lt with he|hik
      · subst k
        exact hji.not_gt hk
      · rcases lt_trichotomy k j with hkj|he|hjk
        · have V₁ : i.val<k.val := hik
          have V₂ : k.val<j.val := hkj
          omega
        · subst k
          exact (lt_irrefl _) hk
        · have K := (hclose hik (hk.trans hji)).1
          have V : j.val<k.val := hjk
          omega)).symm
  refine ⟨Fin.ext ?_,hj⟩
  rw [hj] at himg
  omega

#print axioms sector_perm_inversion_is_swap

end Nuttall
