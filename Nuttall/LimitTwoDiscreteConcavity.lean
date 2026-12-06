import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Zero-safe extrapolation algebra for the discrete concavity in §6. -/
namespace Nuttall.LimitTwo

/-- The two-step form of (6.2) in multiplicative form. Intermediate
entries may vanish. -/
theorem two_step_extrapolation_mul {a b c d : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hab : a*c ≤ b^2) (hbc : b*d ≤ c^2) :
    a*d^2 ≤ c^3 := by
  have h1 := mul_le_mul_of_nonneg_right hab (sq_nonneg d)
  have h2 := pow_le_pow_left₀ (mul_nonneg hb hd) hbc 2
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ = (a*c)*d^2 := by ring
    _ ≤ b^2*d^2 := h1
    _ = (b*d)^2 := by ring
    _ ≤ (c^2)^2 := h2
    _ = _ := by ring

/-- A quotient form usable when the rightmost critical minor is positive. -/
theorem two_step_extrapolation_div {a b c d : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hd : 0 < d)
    (hab : a*c ≤ b^2) (hbc : b*d ≤ c^2) :
    a ≤ c^3/d^2 :=
  (le_div_iff₀ (pow_pos hd 2)).mpr (two_step_extrapolation_mul hc hb hd.le hab hbc)

#print axioms two_step_extrapolation_mul
end Nuttall.LimitTwo
