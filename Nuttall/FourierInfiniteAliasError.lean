import Nuttall.FourierGeometricAliasTail
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Nuttall

open scoped BigOperators

/-- The absolutely convergent DFT of a two-sided Fourier series differs
from its retained coefficient by at most the sum of its exterior aliases. -/
theorem norm_infinite_alias_error {N : ℕ} (hN : 0 < N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {k : ℤ} (hk : 2*|k| < (N:ℤ))
    (c : ℤ → ℂ) {q C : ℝ} (hq : 0≤q) (hq' : q<1) (hC : 0≤C)
    (hc : ∀ m, ‖c m‖ ≤ C*q^m.natAbs) :
    ‖(∑ j ∈ Finset.range N, ∑' m : ℤ, c m*(ζ^(m-k))^j)/(N:ℂ)-c k‖
      ≤ C*(2*q^(N/2)/(1-q)) := by
  classical
  have hn : ‖ζ‖=1 := by
    simpa using congrArg (fun x : NNReal => (x : ℝ)) (hζ.nnnorm_eq_one hN.ne')
  have hs : Summable (fun m : ℤ => q^m.natAbs) :=
    summable_of_sum_le (fun m => pow_nonneg hq m.natAbs)
      (fun F => finite_geometric_tail_int F hq hq' 0 (fun _ _ => Nat.zero_le _))
  have hsC : Summable (fun m : ℤ => C*q^m.natAbs) := hs.mul_left C
  have hS (j : ℕ) (_hj : j ∈ Finset.range N) : Summable (fun m : ℤ => c m*(ζ^(m-k))^j) := by
    refine hsC.of_norm_bounded (fun m => ?_)
    simpa only [norm_mul,norm_pow,norm_zpow,hn,one_zpow,one_pow,mul_one] using hc m
  rw [dft_sample_aliasing_tsum hN hζ c k hS]
  let g (m : ℤ) := if (N:ℤ) ∣ m-k ∧ m≠k then c m else 0
  let s (m : ℤ) := if m=k then c k else 0
  have hg (m : ℤ) : ‖g m‖ ≤ C*q^m.natAbs := by
    by_cases h : (N:ℤ) ∣ m-k ∧ m≠k
    · simpa only [g,ite_eq_left h] using hc m
    · simp [g,h,mul_nonneg hC (pow_nonneg hq _)]
  have hgS : Summable (fun m : ℤ => ‖g m‖) :=
    hsC.of_nonneg_of_le (fun _ => norm_nonneg _) hg
  have hsS : Summable s := by
    dsimp [s]
    exact (hasSum_ite_eq k (c k)).summable
  have he (m : ℤ) : (if (N:ℤ) ∣ m-k then c m else 0) = g m+s m := by
    by_cases hm : m=k
    · subst m
      simp [g,s]
    · by_cases d : (N:ℤ) ∣ m-k <;> simp [g,s,hm,d]
  simp_rw [he]
  rw [hgS.of_norm.tsum_add hsS]
  simp only [s,tsum_ite_eq,add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm hgS).trans (hgS.tsum_le_of_sum_le (fun F => ?_))
  let G := F.filter (fun m => (N:ℤ) ∣ m-k ∧ m≠k)
  calc
    _ = ∑ m∈G,‖c m‖ := by
      simp only [G,Finset.sum_filter,g]
      exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    _ ≤ ∑ m∈G,C*q^m.natAbs := Finset.sum_le_sum fun m _ => hc m
    _ = C*(∑ m∈G,q^m.natAbs) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (finite_geometric_tail_int G hq hq' _ (fun m hm => ?_)) hC
      obtain ⟨hd,hne⟩ := (Finset.mem_filter.mp (show m∈F.filter _ from hm)).2
      have H := alias_index_outside_band hne hk hd
      rw [← Int.natCast_natAbs] at H
      omega

#print axioms norm_infinite_alias_error

end Nuttall
