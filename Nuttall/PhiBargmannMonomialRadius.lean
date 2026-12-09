import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- All three Taylor factors have the same total radial exponents on
the selected index fibre. Thus the radii factor out before summing. -/
theorem bargmann_selected_monomial_radius (B D C r s : ℂ) {i j k : ℕ}
    (hi : k ≤ i) (hj : k ≤ j) :
    (B*r)^(i-k)*(D*s)^(j-k)*(C*r*s)^k =
      r^i*s^j*(B^(i-k)*D^(j-k)*C^k) := by
  simp only [mul_pow]
  calc
    _ = (r^(i-k)*r^k)*(s^(j-k)*s^k)*(B^(i-k)*D^(j-k)*C^k) := by ring
    _ = _ := by rw [← pow_add,← pow_add,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]

theorem bargmann_selected_sum_radius (B D C r s : ℂ) (i j : ℕ) (w : ℕ → ℂ) :
    (∑ k ∈ Finset.range (min i j+1),
      w k*((B*r)^(i-k)*(D*s)^(j-k)*(C*r*s)^k)) =
      r^i*s^j*∑ k ∈ Finset.range (min i j+1), w k*(B^(i-k)*D^(j-k)*C^k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have H := Finset.mem_range.mp hk
  rw [bargmann_selected_monomial_radius B D C r s (by omega) (by omega)]
  ring

#print axioms bargmann_selected_sum_radius

end Nuttall
