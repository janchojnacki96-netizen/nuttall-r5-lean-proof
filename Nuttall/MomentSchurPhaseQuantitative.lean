import Nuttall.MomentSchurPhase
import Nuttall.MomentSchurPhaseLossConstants

namespace Nuttall

open scoped BigOperators
open Filter
open scoped Topology

/-- Combine the finite cosine inequality, cancellation of cross
terms, and the certified scalar phase constants. The premise about
the sum of diagonal moments is explicit; it is not supplied by
the numerical constants. -/
theorem finite_schurPhase_mean_gt {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (t : Finset ι) (w : α → ℝ) (x : ι → α → ℝ)
    (hw : ∀ a ∈ s, 0≤w a) (hnorm : ∑ a ∈ s, w a=1)
    (hzero : ∀ i ∈ t, ∀ j ∈ t, i≠j → ∑ a ∈ s, w a*x i a*x j a=0)
    {A W4 W6 : ℝ} (hA₀ : 0≤A) (h4₀ : 0≤W4) (h6₀ : 0≤W6)
    (hA : A≤phaseMomentUpper)
    (h4 : W4≤phaseWeightedScaled 4 / phaseT^4)
    (h6 : W6≤phaseWeightedScaled 6 / phaseT^6)
    (hdiag : (∑ i ∈ t, ∑ a ∈ s, w a*(x i a)^2)/2 ≤
      (A^2*W6+(3/2:ℝ)*A*W4)/(3*(1-(phaseU/phaseT)^2)^2)) :
    (0.069:ℝ) < ∑ a ∈ s, w a*Real.cos (∑ i ∈ t, x i a) := by
  have H := finite_cos_mean_ge s w (fun a => ∑ i ∈ t, x i a) hw hnorm
  rw [finite_phase_square_sum s t w x hzero] at H
  have H' := hdiag.trans_lt (phase_loss_lt_0931 hA₀ h4₀ h6₀ hA h4 h6)
  linarith only [H,H']

/-- Undo the positive normalization after the finite Schur estimate.
The nonnegative absolute sum has a constant contribution 1, so a
mass at least 1 cannot shrink the positive cosine margin. -/
theorem schurPhase_unscale_lower {a₀ P Z C D : ℝ} {r : ℕ}
    (ha : 0<a₀) (hP : 0<P) (hZ : 1≤Z) (hC : 0.069<C)
    (hD : D = a₀^r * P^r * (Z*C)) :
    0.069*a₀^r*P^r<D := by
  have hC₀ : 0≤C := by linarith only [hC]
  have hZC : C≤Z*C := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ hC₀
  rw [hD]
  have h := mul_lt_mul_of_pos_left (hC.trans_le hZC)
    (show 0<a₀^r*P^r by positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

/-- A non-strict bound survives taking the limit with a fixed stronger
margin. This is why the strict inequality should not be passed
unmodified through a limit of truncations. -/
theorem schurPhase_lower_limit_of_uniform_margin {α : Type*} {L : Filter α} [L.NeBot]
    {D : α → ℝ} {D₀ M c : ℝ} (hD : Filter.Tendsto D L (nhds D₀))
    (hM : c<M) (h : ∀ᶠ i in L, M≤D i) :
    c<D₀ :=
  hM.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hD h)

#print axioms finite_schurPhase_mean_gt
#print axioms schurPhase_unscale_lower

end Nuttall
