import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common-measure half of the first-mode argument in §6. -/
namespace Nuttall.LimitTwo
open MeasureTheory

noncomputable def powerMoment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X : α → ℝ) (n : ℕ) : ℝ := ∫ x, X x ^ n ∂μ

theorem powerMoment_logConvex {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X : α → ℝ) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ X x) (n : ℕ)
    (hi : ∀ j ≤ 2, Integrable (fun x => X x ^ (n+j)) μ)
    (hpos : 0 < powerMoment μ X n) :
    powerMoment μ X (n+1)^2 ≤ powerMoment μ X n * powerMoment μ X (n+2) := by
  let a := powerMoment μ X n
  let b := powerMoment μ X (n+1)
  let c := powerMoment μ X (n+2)
  have h0 : Integrable (fun x => X x ^ n) μ := by simpa using hi 0 (by decide)
  have h1 := hi 1 (by decide)
  have h2 := hi 2 (by decide)
  have hn : 0 ≤ ∫ x, X x^n * (a*X x-b)^2 ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hnonneg] with x hx
    positivity
  have E : (fun x => X x^n * (a*X x-b)^2) =
      fun x => (a^2 * X x^(n+2) - (2*a*b) * X x^(n+1)) + b^2 * X x^n := by
    funext x
    simp only [pow_add]
    ring
  rw [E] at hn
  change 0 ≤ ∫ x, ((fun x => a^2 * X x^(n+2)) - (fun x => (2*a*b) * X x^(n+1))) x +
    b^2 * X x^n ∂μ at hn
  rw [integral_add ((h2.const_mul _).sub (h1.const_mul _)) (h0.const_mul _)] at hn
  simp only [Pi.sub_apply] at hn
  rw [
    integral_sub (h2.const_mul _) (h1.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hn
  change 0 ≤ a^2*c - (2*a*b)*b + b^2*a at hn
  apply (mul_le_mul_iff_left₀ hpos).mp
  change b^2*a ≤ a*c*a
  nlinarith only [hn]

/-- Two steps of log-convex extrapolation for the common moments. -/
theorem firstMode_moment_extrapolate_two {a b c d : ℝ}
    (hc : 0 < c)
    (h₁ : b^2 ≤ a*c) (h₂ : c^2 ≤ b*d) :
    c^3 ≤ a*d^2 := by
  apply (mul_le_mul_iff_left₀ hc).mp
  calc
    _ = (c^2)^2 := by ring
    _ ≤ (b*d)^2 := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
    _ = b^2*d^2 := by ring
    _ ≤ (a*c)*d^2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = _ := by ring

#print axioms powerMoment_logConvex
#print axioms firstMode_moment_extrapolate_two
end Nuttall.LimitTwo
