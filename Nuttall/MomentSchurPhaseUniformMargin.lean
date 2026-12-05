import Nuttall.MomentSchurPhaseQuantitative

namespace Nuttall

open scoped BigOperators Topology
open Filter

/-- Use a fixed margin before taking the limit. The older upper
bound 0.931 alone would not give strict positivity at the requested
cutoff after taking a limit. -/
theorem phase_loss_le_09304 {A W4 W6 : ℝ} (hA₀ : 0 ≤ A) (h4₀ : 0 ≤ W4) (h6₀ : 0 ≤ W6)
    (hA : A ≤ phaseMomentUpper) (h4 : W4 ≤ phaseWeightedScaled 4 / phaseT^4)
    (h6 : W6 ≤ phaseWeightedScaled 6 / phaseT^6) :
    (A^2*W6+(3/2:ℝ)*A*W4)/(3*(1-(phaseU/phaseT)^2)^2) ≤ 0.9304 := by
  have H := hA.trans phase_moment_upper_bound.le
  have H4 := h4.trans phase_weighted_four_bound.le
  have H6 := h6.trans phase_weighted_six_bound.le
  have J6 : A^2*W6 ≤ (39752*10^27:ℝ)^2*((1.76582:ℝ)/10^63) :=
    mul_le_mul (pow_le_pow_left₀ hA₀ H 2) H6 h6₀ (by norm_num)
  have J4 : (3/2:ℝ)*A*W4 ≤ (3/2:ℝ)*(39752*10^27)*((2.64660:ℝ)/10^38) :=
    mul_le_mul (mul_le_mul_of_nonneg_left H (by norm_num)) H4 h4₀ (by norm_num)
  refine (div_le_div_of_nonneg_right (add_le_add J6 J4)
    (mul_nonneg (by norm_num) (sq_nonneg _))).trans ?_
  norm_num [phaseU,phaseT]

theorem finite_schurPhase_mean_ge_00696 {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (t : Finset ι) (w : α → ℝ) (x : ι → α → ℝ)
    (hw : ∀ a ∈ s, 0≤w a) (hnorm : ∑ a ∈ s, w a=1)
    (hzero : ∀ i ∈ t, ∀ j ∈ t, i≠j → ∑ a ∈ s, w a*x i a*x j a=0)
    {A W4 W6 : ℝ} (hA₀ : 0≤A) (h4₀ : 0≤W4) (h6₀ : 0≤W6)
    (hA : A≤phaseMomentUpper)
    (h4 : W4≤phaseWeightedScaled 4 / phaseT^4)
    (h6 : W6≤phaseWeightedScaled 6 / phaseT^6)
    (hdiag : (∑ i ∈ t, ∑ a ∈ s, w a*(x i a)^2)/2 ≤
      (A^2*W6+(3/2:ℝ)*A*W4)/(3*(1-(phaseU/phaseT)^2)^2)) :
    (0.0696:ℝ) ≤ ∑ a ∈ s, w a * Real.cos (∑ i ∈ t, x i a) := by
  have H := finite_cos_mean_ge s w (fun a => ∑ i ∈ t, x i a) hw hnorm
  rw [finite_phase_square_sum s t w x hzero] at H
  have H' := hdiag.trans (phase_loss_le_09304 hA₀ h4₀ h6₀ hA h4 h6)
  linarith only [H,H']

/-- The extra 0.0006 is independent of the truncation, so the exact
strict bound in the manuscript survives coefficientwise convergence. -/
theorem schurPhase_exact_lower_of_truncations {α : Type*} {L : Filter α} [L.NeBot]
    {D C Z : α → ℝ} {D₀ a₀ P : ℝ} {r : ℕ}
    (ha : 0<a₀) (hP : 0<P) (hD : Tendsto D L (𝓝 D₀))
    (h : ∀ᶠ i in L, 1≤Z i ∧ (0.0696:ℝ)≤C i ∧
        D i = a₀^r * P^r * (Z i*C i)) :
    (0.069:ℝ)*a₀^r*P^r < D₀ := by
  have hscale : 0<a₀^r*P^r := by positivity
  apply schurPhase_lower_limit_of_uniform_margin hD
    (M:=(0.0696:ℝ)*(a₀^r*P^r))
  · simpa only [mul_assoc] using mul_lt_mul_of_pos_right (by norm_num : (0.069:ℝ)<0.0696) hscale
  · filter_upwards [h] with i hi
    obtain ⟨hZ,hC,hDi⟩ := hi
    have hc₀ : 0≤C i := (by norm_num : (0:ℝ)≤0.0696).trans hC
    have hc : C i ≤ Z i*C i := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ hc₀
    rw [hDi,mul_comm (0.0696:ℝ)]
    exact mul_le_mul_of_nonneg_left (hC.trans hc) hscale.le

#print axioms phase_loss_le_09304
#print axioms schurPhase_exact_lower_of_truncations

end Nuttall
