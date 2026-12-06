import Nuttall.ShiftParityLayerWeights

namespace Nuttall

open scoped BigOperators

/-- The nonnegative expression inside the layer Frobenius square root. -/
noncomputable def parityLayerRealScore (m : ℕ) (x : ℝ) (F : ℕ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, x^a * (2*(∑ j ∈ Finset.range a, x^j)+x^a) * (F a)^2) +
    2*x^m/(1-x)^2

/-- Use a common upper bound for the geometric base in all terms and
an independently certified upper envelope on each Gaussian mean. -/
theorem parityLayerRealScore_mono {m : ℕ} {x y : ℝ} {F G : ℕ → ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hF : ∀ a < m, 0 ≤ F a) (hFG : ∀ a < m, F a ≤ G a) :
    parityLayerRealScore m x F ≤ parityLayerRealScore m y G := by
  have hy₀ : 0 ≤ y := hx.trans hxy
  have hpow (j : ℕ) : x^j ≤ y^j := pow_le_pow_left₀ hx hxy j
  have hinner (a : ℕ) : (∑ j ∈ Finset.range a, x^j) ≤ ∑ j ∈ Finset.range a, y^j :=
    Finset.sum_le_sum (fun j _ => hpow j)
  unfold parityLayerRealScore
  apply add_le_add
  · apply Finset.sum_le_sum
    intro a ha
    have hlt := Finset.mem_range.mp ha
    have hxsum : 0 ≤ (∑ j ∈ Finset.range a, x^j) :=
      Finset.sum_nonneg fun j _ => pow_nonneg hx j
    have h1 := mul_le_mul_of_nonneg_left (hinner a) (show (0:ℝ) ≤ 2 by norm_num)
    have h2 := add_le_add h1 (hpow a)
    have h3 := mul_le_mul (hpow a) h2 (by positivity) (pow_nonneg hy₀ a)
    exact mul_le_mul h3 (pow_le_pow_left₀ (hF a hlt) (hFG a hlt) 2)
      (sq_nonneg _) (by positivity)
  · have hs : (1-y)^2 ≤ (1-x)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow m) (by norm_num)) (sq_nonneg _) |>.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)

/-- Exact rational counterpart of the real square score. It can be
rounded once at the end rather than rounding each individual layer. -/
def parityLayerRatScore (m : ℕ) (x : ℚ) (F : ℕ → ℚ) : ℚ :=
  (∑ a ∈ Finset.range m, x^a * (2*(∑ j ∈ Finset.range a, x^j)+x^a) * (F a)^2) +
    2*x^m/(1-x)^2

theorem parityLayerRatScore_cast (m : ℕ) (x : ℚ) (F : ℕ → ℚ) :
    (parityLayerRatScore m x F:ℝ) = parityLayerRealScore m x (fun a => (F a:ℝ)) := by
  unfold parityLayerRatScore parityLayerRealScore
  push_cast <;> rfl

#print axioms parityLayerRealScore_mono
#print axioms parityLayerRatScore_cast

end Nuttall
