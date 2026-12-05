import Nuttall.MomentCauchyScalarBound
import Nuttall.MomentRadiusGapThreshold
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace Nuttall

open scoped BigOperators

/-- All ratios across the gap, including earlier rows of the prefix,
have the same bound. The zero-based index of the last prefix entry
is `i`; the number of prefix entries is `i+1`. -/
theorem cauchy_rectangular_ratio_le {R : ℕ → ℝ} {w : ℕ → ℂ}
    (hR : ∀ j, 0 < R j) (hMono : Monotone R)
    (hNorm : ∀ j, ‖w j‖ = (R j ^ 2)⁻¹)
    {i a b : ℕ} (ha : a ≤ i) (hb : i < b) :
    ‖w b / w a‖ ≤ radiusGapRatio R i := by
  rw [norm_div, hNorm b, hNorm a, inv_div_inv, radiusGapRatio, div_pow]
  exact div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (hR a).le (hMono ha) 2)
    (pow_pos (hR (i+1)) 2) (pow_le_pow_left₀ (hR (i+1)).le (hMono hb) 2)

/-- The scalar mass across the gap, using all rows of the selected
prefix. The infinite tail has finite mass by norm summability. -/
noncomputable def cauchyRectangularMass (R : ℕ → ℝ) (w : ℕ → ℂ) (i : ℕ) : ℝ :=
  (∑ a ∈ Finset.range (i+1), R a ^ 2) *
    (∑' b : {b : ℕ // i < b}, ‖w b.val‖)

theorem cauchy_rectangular_mass_le {R : ℕ → ℝ} {w : ℕ → ℂ}
    (hNorm : ∀ a, ‖w a‖ = (R a ^ 2)⁻¹)
    (hS : Summable (fun a => ‖w a‖)) {i : ℕ}
    (s : Finset {b : ℕ // i < b}) :
    (∑ p ∈ Finset.range (i+1) ×ˢ s, ‖w p.2.val / w p.1‖) ≤
      cauchyRectangularMass R w i := by
  have H := hS.subtype (fun b => i < b)
  rw [Finset.sum_product, cauchyRectangularMass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  calc
    _ = (R a ^ 2) * (∑ b ∈ s, ‖w b.val‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [norm_div, hNorm a, div_inv_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (H.sum_le_tsum s (fun b _ => norm_nonneg (w b.val))) (sq_nonneg _)

/-- The quantitative majorant for the entire Cauchy rectangle.
Unlike a separate bound strictly below one at each truncation,
the displayed exponential supplies the same strict margin for
every truncation and can therefore be used after taking limits. -/
theorem cauchy_rectangular_relative_majorant {R : ℕ → ℝ} {w : ℕ → ℂ}
    (hR : ∀ b, 0 < R b) (hMono : Monotone R)
    (hNorm : ∀ b, ‖w b‖ = (R b ^ 2)⁻¹)
    (hS : Summable (fun b => ‖w b‖))
    {i : ℕ} (hgap : strictRadiusGap R i)
    (s : Finset {b : ℕ // i < b}) (l : ℕ) :
    let q := radiusGapRatio R i
    let v := 1+(1-q)/2
    let x := fun p : ℕ × {b : ℕ // i < b} => ‖w p.2.val / w p.1‖
    (v^l)⁻¹ * (∏ p ∈ Finset.range (i+1) ×ˢ s, (1+x p)/(1-v*x p)) ≤
      Real.exp (-(l:ℝ)*(1-q)/3+4*cauchyRectangularMass R w i/(1-q)) := by
  dsimp only
  apply cauchy_finite_relative_majorant_le
  · exact sq_nonneg _
  · exact radiusGapRatio_lt_one (hR i).le hgap
  · exact fun _ _ => norm_nonneg _
  · intro p hp
    have ha := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    exact cauchy_rectangular_ratio_le hR hMono hNorm (Nat.le_of_lt_succ ha) p.2.property
  · exact cauchy_rectangular_mass_le hNorm hS s

#print axioms cauchy_rectangular_relative_majorant

end Nuttall
