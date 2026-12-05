import Nuttall.MomentSchurRectangleRotation
import Mathlib.Order.Interval.Finset.Fin

namespace Nuttall

open scoped BigOperators

/-- Height of a column of a straight shape. -/
def schurColumnHeight {n r : ℕ} (μ : Fin n → ℕ) (j : Fin r) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => j.val<μ i)).card

theorem schurColumnHeight_le {n r : ℕ} (μ : Fin n → ℕ) (j : Fin r) :
    schurColumnHeight μ j≤n := by
  simpa only [schurColumnHeight,Finset.card_univ,Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (Finset.univ.filter (fun i : Fin n => j.val<μ i)))

/-- In a partition each column occupies an initial segment of the rows. -/
theorem schurColumnHeight_mem_iff {n r : ℕ} {μ : Fin n → ℕ} (hμ : Antitone μ)
    (j : Fin r) (i : Fin n) : j.val<μ i ↔ i.val<schurColumnHeight μ j := by
  constructor
  · intro h
    have H : Finset.Iic i ⊆ Finset.univ.filter (fun k : Fin n => j.val<μ k) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans_le (hμ (Finset.mem_Iic.mp hk))⟩
    have J := Finset.card_le_card H
    rw [Fin.card_Iic] at J
    exact Nat.lt_of_succ_le J
  · intro h
    by_contra hn
    have H : Finset.univ.filter (fun k : Fin n => j.val<μ k) ⊆ Finset.Iio i := by
      intro k hk
      refine Finset.mem_Iio.mpr (lt_of_not_ge ?_)
      intro hki
      have HP := (Finset.mem_filter.mp hk).2
      exact hn (HP.trans_le (hμ hki))
    have J := Finset.card_le_card H
    rw [Fin.card_Iio] at J
    exact (not_lt_of_ge J) h

/-- The rotated complement reverses the order of the columns and
subtracts each original height from the rectangle's height. -/
theorem schurColumnHeight_rotated_complement {n r : ℕ} (μ : Fin n → ℕ) (j : Fin r) :
    schurColumnHeight (schurRotatedRectangleShape r μ) j = n-schurColumnHeight μ j.rev := by
  classical
  let S := (Finset.univ : Finset (Fin n)).filter
    (fun i => j.val<schurRotatedRectangleShape r μ i)
  let T := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ j.rev.val<μ i)
  have he (i : Fin n) : j.val<schurRotatedRectangleShape r μ i ↔ ¬ j.rev.val<μ i.rev := by
    have hi := j.isLt
    simp only [schurRotatedRectangleShape,Fin.val_rev]
    omega
  have E : S.map Fin.revPerm.toEmbedding=T := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk,hki⟩ := Finset.mem_map.mp hi
      have H := (he k).mp (Finset.mem_filter.mp hk).2
      have h' : k.rev=i := hki
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h' ▸ H⟩
    · intro hi
      refine Finset.mem_map.mpr ⟨i.rev, ?_,Fin.rev_rev i⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(he i.rev).mpr ?_⟩
      simpa only [Fin.rev_rev] using (Finset.mem_filter.mp hi).2
  have H := congrArg Finset.card E
  rw [Finset.card_map] at H
  have Q := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun i => j.rev.val<μ i)
  simp only [Finset.card_univ,Fintype.card_fin] at Q
  change schurColumnHeight μ j.rev + T.card = n at Q
  change S.card = n-schurColumnHeight μ j.rev
  omega

#print axioms schurColumnHeight_mem_iff
#print axioms schurColumnHeight_rotated_complement

end Nuttall
