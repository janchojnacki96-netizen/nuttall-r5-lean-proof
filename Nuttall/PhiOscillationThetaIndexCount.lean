import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

namespace Nuttall

open Set

/-- Uniform count of indices in the bounded-parameter theta ranges. -/
theorem phiOscillation_bounded_index_count {lo A n a : ℝ}
    (hlo : 0 < lo) (hn : 1 ≤ n) (ha : lo ≤ a) :
    let S := {j : ℕ | a*((j:ℝ)/n)^2 ≤ A}
    S.Finite ∧ (S.ncard:ℝ) ≤ (Real.sqrt (A/lo)+2)*n := by
  let S := {j : ℕ | a*((j:ℝ)/n)^2 ≤ A}
  let T := n*Real.sqrt (A/lo)
  let N := Nat.ceil T
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hT : 0 ≤ T := by unfold T; positivity
  have hs : S ⊆ Iic N := by
    intro j hj
    have hx : lo*((j:ℝ)/n)^2 ≤ A :=
      (mul_le_mul_of_nonneg_right ha (sq_nonneg ((j:ℝ)/n))).trans hj
    have hx' : ((j:ℝ)/n)^2 ≤ A/lo := (le_div_iff₀ hlo).mpr (by linarith only [hx, mul_comm lo (((j:ℝ)/n)^2)])
    have hj' : (j:ℝ) ≤ T :=
      (div_le_iff₀ hn0).mp (Real.le_sqrt_of_sq_le hx') |>.trans_eq (mul_comm _ _)
    exact_mod_cast (hj'.trans (Nat.le_ceil T))
  have hf : (Iic N : Set ℕ).Finite := Set.finite_Iic _
  refine ⟨hf.subset hs,?_⟩
  have hcount := Set.ncard_le_ncard hs hf
  have hN : (Iic N : Set ℕ).ncard = N+1 := by
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
  rw [hN] at hcount
  have hcount' : (S.ncard:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hcount
  have hceil : (N:ℝ) < T+1 := Nat.ceil_lt_add_one hT
  unfold T at hceil
  nlinarith only [hcount',hceil,hn]

#print axioms phiOscillation_bounded_index_count

end Nuttall
