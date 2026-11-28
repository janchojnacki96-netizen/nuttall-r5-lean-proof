import Nuttall.PhiOscillationSeparation
import Nuttall.PhiOscillationLocalExpansion

namespace Nuttall

/-- A strictly smaller band width leaves a uniform height margin over
every nearby competing theta summand. -/
theorem phiOscillation_local_competitor_height_gap {H : ℝ → ℝ} {x h α b₁ b₂ τ : ℝ}
    {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hne : j ≠ n)
    (hα : 0 ≤ α) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hsep : α+h ≤ 2*(n:ℝ)/((n:ℝ)+1)) (hx : |x| ≤ h/(n:ℝ))
    (hxloc : |x| ≤ τ) (hjloc : |x+2*Real.log ((j:ℝ)/(n:ℝ))| ≤ τ)
    (hquad : ∀ x : ℝ, |x| ≤ τ → b₁*x^2 ≤ H 0-H x ∧ H 0-H x ≤ b₂*x^2) :
    (b₁*α^2-b₂*h^2)/(n:ℝ)^2 ≤ H x-H (x+2*Real.log ((j:ℝ)/(n:ℝ))) := by
  let y := x+2*Real.log ((j:ℝ)/(n:ℝ))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsep' : α/(n:ℝ) ≤ 2/((n:ℝ)+1)-h/(n:ℝ) := by
    have hs := div_le_div_of_nonneg_right hsep hn'.le
    have ht : 2*(n:ℝ)/((n:ℝ)+1)/(n:ℝ) = 2/((n:ℝ)+1) := by
      field_simp [hn'.ne']
    rw [ht, add_div] at hs
    linarith only [hs]
  have hy : α/(n:ℝ) ≤ |y| :=
    hsep'.trans (phiOscillation_competitor_parameter_abs_ge hn hj hne hx)
  have hy₂ : (α/(n:ℝ))^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (div_nonneg hα hn'.le) hy 2
  have hx₂ : x^2 ≤ (h/(n:ℝ))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hyH : b₁*(α/(n:ℝ))^2 ≤ H 0-H y :=
    (mul_le_mul_of_nonneg_left hy₂ hb₁).trans (hquad y hjloc).1
  have hxH : H 0-H x ≤ b₂*(h/(n:ℝ))^2 :=
    (hquad x hxloc).2.trans (mul_le_mul_of_nonneg_left hx₂ hb₂)
  rw [show (b₁*α^2-b₂*h^2)/(n:ℝ)^2 = b₁*(α/(n:ℝ))^2-b₂*(h/(n:ℝ))^2 by
    rw [sub_div, div_pow, div_pow, mul_div_assoc, mul_div_assoc]]
  linarith only [hyH,hxH]

#print axioms phiOscillation_local_competitor_height_gap

end Nuttall
