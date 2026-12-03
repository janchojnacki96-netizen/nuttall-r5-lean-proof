import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Nuttall

open scoped BigOperators

private def bargmannCoefficientTriple (i j : ℕ) : ℕ ↪ ℕ × ℕ × ℕ :=
  ⟨fun k => (i-k,j-k,k),fun _ _ h => congrArg (fun l : ℕ × ℕ × ℕ => l.2.2) h⟩

/-- The selected mode of three Taylor series indexed by u,v,k,
where the third monomial contributes to both variables, is a finite
sum over k ≤ min(i,j). -/
theorem bargmann_selected_expCoefficient (i j : ℕ) (w : ℕ × ℕ × ℕ → ℂ) :
    (∑' t : ℕ × ℕ × ℕ, if t.1+t.2.2=i ∧ t.2.1+t.2.2=j then w t else 0) =
      ∑ k ∈ Finset.range (min i j+1), w (i-k,j-k,k) := by
  let s := (Finset.range (min i j+1)).map (bargmannCoefficientTriple i j)
  rw [tsum_eq_sum (s:=s)]
  · unfold s
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k hk
    have H := Finset.mem_range.mp hk
    have hi : k ≤ i := by omega
    have hj : k ≤ j := by omega
    change (if (i-k)+k=i ∧ (j-k)+k=j then w (i-k,j-k,k) else 0) = w (i-k,j-k,k)
    rw [if_pos ⟨Nat.sub_add_cancel hi,Nat.sub_add_cancel hj⟩]
  · intro t ht
    split_ifs with h
    · exfalso
      obtain ⟨hi,hj⟩ := h
      have hk : t.2.2 ∈ Finset.range (min i j+1) := by
        apply Finset.mem_range.mpr
        omega
      apply ht
      apply Finset.mem_map.mpr
      refine ⟨t.2.2,hk,?_⟩
      rcases t with ⟨u,v,k⟩
      change u+k=i at hi
      change v+k=j at hj
      have hu : i-k = u := by omega
      have hv : j-k = v := by omega
      change (i-k,j-k,k) = (u,v,k)
      rw [hu,hv]
    · rfl

#print axioms bargmann_selected_expCoefficient

end Nuttall
