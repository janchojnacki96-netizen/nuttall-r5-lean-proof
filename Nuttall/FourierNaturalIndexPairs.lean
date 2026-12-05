import Mathlib.Algebra.BigOperators.Intervals

namespace Nuttall

open scoped BigOperators

/-- Pair the circular array indices `k` and `2*m-k`, separating
the two fixed indices zero and Nyquist. -/
theorem sum_circular_index_pairs {R : Type*} [AddCommMonoid R]
    (m : ℕ) (hm : 0 < m) (f : ℕ → R) :
    (∑ j ∈ Finset.range (2*m), f j) =
      f 0+f m+∑ j ∈ Finset.range (m-1), (f (j+1)+f (2*m-(j+1))) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hs : (∑ j ∈ Finset.range n, f ((n+1)+(j+1))) =
      ∑ j ∈ Finset.range n, f (2*(n+1)-(j+1)) := by
    calc
      _ = ∑ j ∈ Finset.range n, f ((n+1)+((n-1-j)+1)) :=
        (Finset.sum_range_reflect (fun j => f ((n+1)+(j+1))) n).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have h := Finset.mem_range.mp hj
        congr 1
        omega
  rw [show 2*n.succ = n.succ+n.succ by omega,Finset.sum_range_add]
  rw [Finset.sum_range_succ' f n,
    Finset.sum_range_succ' (fun j => f (n.succ+j)) n]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Finset.sum_add_distrib,add_zero]
  rw [hs,show 2*(n+1) = n+(n+(1+1)) by omega]
  ac_rfl

end Nuttall
