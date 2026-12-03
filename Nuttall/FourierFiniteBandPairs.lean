import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Nuttall

open scoped BigOperators

/-- Split the retained Fourier band into its zero mode and opposite
frequency pairs. The endpoints at the Nyquist boundary are excluded. -/
theorem sum_symmetric_open_int_band {R : Type*} [AddCommMonoid R]
    (m : ℤ) (hm : 0 < m) (f : ℤ → R) :
    (∑ k ∈ Finset.Ioo (-m) m, f k) =
      f 0 + ∑ k ∈ Finset.Ioo (0:ℤ) m, (f k+f (-k)) := by
  let P := Finset.Ioo (0:ℤ) m
  let M := Finset.Ioo (-m) 0
  let e : ℤ ↪ ℤ := ⟨Neg.neg,neg_injective⟩
  have he (k : ℤ) : e k = -k := rfl
  have huv : Finset.Ioo (-m) m = insert 0 (P ∪ M) := by
    ext x
    simp only [P,M,Finset.mem_Ioo,Finset.mem_insert,Finset.mem_union]
    omega
  have hzero : (0:ℤ) ∉ P ∪ M := by simp [P,M]
  have hdis : Disjoint P M := Finset.disjoint_left.mpr (by
    intro k hp hn
    simp only [P,M,Finset.mem_Ioo] at hp hn
    omega)
  have hmap : M = P.map e := by
    ext k
    simp only [M,P,Finset.mem_Ioo,Finset.mem_map,he]
    constructor
    · intro hk
      exact ⟨-k,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by omega,by omega⟩
  rw [huv,Finset.sum_insert hzero,Finset.sum_union hdis,hmap,Finset.sum_map]
  simp [P,he,Finset.sum_add_distrib]

end Nuttall
