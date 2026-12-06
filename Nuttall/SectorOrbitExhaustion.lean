import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image

namespace Nuttall

open scoped BigOperators

variable {α β K : Type*} [DecidableEq α]

/-- Initial representatives together with their partners, with a
fixed point included only once. -/
def sectorOrbitPrefix (σ : α → α) (e : ℕ → α) (n : ℕ) : Finset α :=
  (Finset.range n).biUnion fun i => {e i,σ (e i)}

theorem sectorOrbitPrefix_monotone (σ : α → α) (e : ℕ → α) :
    Monotone (sectorOrbitPrefix σ e) := by
  intro m n h a ha
  obtain ⟨i,hi,hia⟩ := Finset.mem_biUnion.mp ha
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr
    ((Finset.mem_range.mp hi).trans_le h),hia⟩

theorem sectorOrbitPrefix_covers [LinearOrder K] (σ : α → α) (hσ : Function.Involutive σ)
    (key : α → K) (e : ℕ → α)
    (hcover : ∀ a, key a ≤ key (σ a) → ∃ j, e j=a) :
    ∀ a, ∃ n, a∈sectorOrbitPrefix σ e n := by
  intro a
  by_cases h : key a≤key (σ a)
  · obtain ⟨j,hj⟩ := hcover a h
    exact ⟨j+1,Finset.mem_biUnion.mpr ⟨j,by simp,by simp [hj]⟩⟩
  · have H : key (σ a) ≤ key (σ (σ a)) := by
      rw [hσ a]
      exact (lt_of_not_ge h).le
    obtain ⟨j,hj⟩ := hcover (σ a) H
    exact ⟨j+1,Finset.mem_biUnion.mpr ⟨j,by simp,by simp [hj,hσ a]⟩⟩

private theorem sectorOrbit_eq_implies_rep_eq [LinearOrder K]
    (σ : α → α) (hσ : Function.Involutive σ) (key : α → K)
    (hfixed : ∀ a, key a = key (σ a) → σ a=a) {a b : α}
    (ha : key a ≤ key (σ a)) (hb : key b ≤ key (σ b))
    (h : σ a=b) : a=b := by
  have H : key (σ a) ≤ key a := by simpa only [← h,hσ a] using hb
  exact (hfixed a (le_antisymm ha H)).symm.trans h

theorem prod_sectorOrbitPrefix [CommMonoid β] [LinearOrder K]
    (σ : α → α) (hσ : Function.Involutive σ) (key : α → K)
    (hfixed : ∀ a, key a = key (σ a) → σ a=a)
    (e : ℕ → α) (he : Function.Injective e)
    (hkey : ∀ j, key (e j)≤key (σ (e j))) (f : α → β) (n : ℕ) :
    (∏ a ∈ sectorOrbitPrefix σ e n, f a) =
      ∏ j ∈ Finset.range n, if σ (e j)=e j then f (e j) else f (e j)*f (σ (e j)) := by
  have HD : ∀ i j, i ≠ j → Disjoint ({e i,σ (e i)} : Finset α) {e j,σ (e j)} := by
    intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    apply hij
    apply he
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact ha.symm.trans hb
    · exact (sectorOrbit_eq_implies_rep_eq σ hσ key hfixed (hkey j) (hkey i) (hb.symm.trans ha)).symm
    · exact sectorOrbit_eq_implies_rep_eq σ hσ key hfixed (hkey i) (hkey j) (ha.symm.trans hb)
    · exact hσ.injective (ha.symm.trans hb)
  classical
  unfold sectorOrbitPrefix
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl ?_
    intro j _
    by_cases h : σ (e j)=e j
    · simp [h]
    · have h' : e j ≠ σ (e j) := Ne.symm h
      simp [Finset.prod_insert,h,h']
  · intro i _ j _ hij
    exact HD i j hij

#print axioms sectorOrbitPrefix_covers
#print axioms prod_sectorOrbitPrefix

end Nuttall
