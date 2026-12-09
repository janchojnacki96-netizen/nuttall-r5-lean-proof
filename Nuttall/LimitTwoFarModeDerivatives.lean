import Nuttall.LimitTwoFarModeCauchy
import Nuttall.PhiOscillationSeries

namespace Nuttall.LimitTwo

open Complex

/-- Uniform inequality (10.3) on the real interval `[t₀, t₁]`.
It applies to the actual derivative of every distant positive mode and to
their absolute sum. Neither hypothesis nor constant depends on the order. -/
theorem exists_far_theta_derivative_abs_tsum_le {t₀ t₁ δ : ℝ}
    (ht : t₀ ≤ t₁) (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {h : ℕ}, 0 < h → ∀ {t : ℝ},
      t₀ ≤ t → t ≤ t₁ →
      let X (j : ℕ) := Real.pi * Real.exp (4 * t) * (j : ℝ)^2
      let g (j : ℕ) := if 0 < j ∧ δ ≤ |Real.log (X j / (h * (2 / Real.pi)))| then
        |iteratedDeriv h (W5.phiSummand j) t| else 0
      Summable g ∧ (∑' j, g j) ≤ C * ((h : ℝ)^2 * Real.sqrt h) *
        (h.factorial * (Real.pi / 8)⁻¹ ^ h * Real.exp (-(h : ℝ) * γ)) := by
  let b (t : ℝ) := Real.pi * Real.exp (4 * t)
  have hb (t : ℝ) : 0 < b t := by dsimp [b]; positivity
  have hbmono : Monotone b := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Real.pi_pos.le
  obtain ⟨C, γ, hC, hγ, hcoeff⟩ :=
    exists_far_theta_coefficients_tsum_le (hb t₀) (hbmono ht) hδ
  refine ⟨C * Real.exp t₁, γ, by positivity, hγ, ?_⟩
  intro h hh t ht₀ ht₁ X g
  let δtest (j : ℕ) := 0 < j ∧ δ ≤ |Real.log (X j / (h * (2 / Real.pi)))|
  let u (j : ℕ) := if δtest j then ‖phiOscillationCoefficient h (X j : ℂ)‖ else 0
  have hdata : Summable u ∧ (∑' j, u j) ≤ C * ((h : ℝ)^2 * Real.sqrt h) *
      ((Real.pi / 2)⁻¹ ^ h * Real.exp (-(h : ℝ) * γ)) := by
    exact hcoeff hh (hbmono ht₀) (hbmono ht₁)
  let F : ℝ := 4^h * h.factorial * Real.exp t
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hX (j : ℕ) : phiComplexCoordinate j (t : ℂ) = (X j : ℂ) := by
    simp only [phiComplexCoordinate, X, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_ofNat]
    ring
  have hg (j : ℕ) : 0 ≤ g j := by dsimp only [g]; split <;> positivity
  have hdom (j : ℕ) : g j ≤ F * u j := by
    change (if δtest j then |iteratedDeriv h (W5.phiSummand j) t| else 0) ≤ _
    by_cases hj : δtest j
    · simp only [u, if_pos hj, iteratedDeriv_phiSummand_eq_oscillationCoefficient, hX]
      rw [← show F = 4^h * h.factorial * Real.exp t from rfl, abs_mul, abs_of_nonneg hF]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hF
    · simp [hj, u]
  have hsumu : Summable (fun j => F * u j) := hdata.1.mul_left F
  have hsumg := Summable.of_nonneg_of_le hg hdom hsumu
  refine ⟨hsumg, (hsumg.tsum_le_tsum hdom hsumu).trans ?_⟩
  rw [tsum_mul_left]
  have hradius : (4 : ℝ) * (Real.pi / 2)⁻¹ = (Real.pi / 8)⁻¹ := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  calc
    _ ≤ F * (C * ((h : ℝ)^2 * Real.sqrt h) *
        ((Real.pi / 2)⁻¹ ^ h * Real.exp (-(h : ℝ) * γ))) :=
      mul_le_mul_of_nonneg_left hdata.2 hF
    _ = (C * Real.exp t) * ((h : ℝ)^2 * Real.sqrt h) *
        (h.factorial * (Real.pi / 8)⁻¹ ^ h * Real.exp (-(h : ℝ) * γ)) := by
      rw [← hradius, mul_pow]
      dsimp [F]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht₁) hC.le)
          (by positivity)) (by positivity)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_far_theta_derivative_abs_tsum_le
