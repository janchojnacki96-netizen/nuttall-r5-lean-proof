import Nuttall.PhiOscillationGaussianAsymptotic
import Nuttall.PhiOscillationSaddleWindow

namespace Nuttall

open Complex Filter MeasureTheory Set
open scoped Topology

/-- Exponential decay on the two outer strips persists after the Gaussian
normalization by the square root of the order. -/
private theorem phiOscillation_outer_decay_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℝ => Real.sqrt k * Real.exp (-(c/4)*k^(1/5:ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5/2) (c/4) (by positivity)).comp
    (tendsto_rpow_atTop (by norm_num : 0 < (1/5:ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with k hk
  simp only [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hk]
  norm_num

/-- Uniform one-saddle asymptotic on a fixed angular neighborhood. The
curvature and cubic bound determine how small the neighborhood must be. -/
theorem phiOscillationSaddle_gaussian_neighborhood_asymptotic {A W c δ ε : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hsmall : (2*(A*Real.exp (W*Real.exp 1)+1))*δ ≤ c/4) (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, 0 < k ∧ ∀ a w : ℂ,
      ‖a‖ ≤ A → ‖w‖ ≤ W → c ≤ (1+w).re → a*w*exp w = -1 →
      ‖Real.sqrt k • (∫ v in -δ..δ,
        phiOscillationSaddleAmplitude k a w v * exp ((k:ℂ)*
          (phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))) -
        (2*a^2*exp (9*w/4))*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)‖ < ε := by
  let B := 2*A^2*Real.exp (9/4*W)*
    (1+(9/4*W*δ)*Real.exp (9/4*W*δ)) + (3*A)*Real.exp (5/4*W)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hcut : ∀ᶠ k : ℝ in atTop, k^(-2/5:ℝ) < δ := by
    have ht : Tendsto (fun k : ℝ => k^(-2/5:ℝ)) atTop (𝓝 0) := by
      simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : 0 < (2/5:ℝ))
    exact ht.eventually_lt_const hδ
  have htail : ∀ᶠ k : ℝ in atTop,
      (2*δ*B)*(Real.sqrt k*Real.exp (-(c/4)*k^(1/5:ℝ))) < ε/2 := by
    have h := (phiOscillation_outer_decay_tendsto_zero hc).const_mul (2*δ*B)
    simpa using h.eventually_lt_const (show (2*δ*B)*0 < ε/2 by simpa using (half_pos hε))
  filter_upwards [phiOscillationSaddle_inner_asymptotic hA hW hc (half_pos hε),
    hcut, htail, eventually_ge_atTop (1:ℝ)] with k ⟨hk, hinner⟩ htk htailk hk1
  refine ⟨hk, fun a w ha hw hq hs => ?_⟩
  let amp := phiOscillationSaddleAmplitude k a w
  have hamp : Continuous amp := by unfold amp phiOscillationSaddleAmplitude; fun_prop
  have hm := phiOscillationSaddle_amplitude_center_le ha hw
  have hB (v : ℝ) (hv : |v| ≤ δ) : ‖amp v‖ ≤ B := by
    have hdiv : 3*A/k ≤ 3*A := (div_le_iff₀ hk).mpr (by
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hk1)])
    calc
      _ = ‖(amp v-2*a^2*exp (9*w/4))+2*a^2*exp (9*w/4)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by
        dsimp [B, amp]
        have h := phiOscillationSaddle_amplitude_error ha hw hk hv
        have hj := mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg (5/4*W))
        linarith
  let t := k^(-2/5:ℝ)
  let f (v : ℝ) := amp v*exp ((k:ℂ)*
    (phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))
  let P := Real.sqrt k • (∫ v in -δ..δ, f v)
  let Q := Real.sqrt k • (∫ v in -t..t, f v)
  let R := (2*a^2*exp (9*w/4))*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)
  change ‖P-R‖ < ε
  have houter := phiOscillationSaddle_outer_integral_le ha hw hk hc.le hq hs
    hδ' hsmall htk.le hamp hB
  have hPQ : ‖P-Q‖ < ε/2 := by
    dsimp only [P, Q]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (mul_le_mul_of_nonneg_left houter (Real.sqrt_nonneg _)).trans_lt
    apply lt_of_le_of_lt _ htailk
    have ht0 : 0 ≤ t := Real.rpow_nonneg hk.le _
    calc
      _ = (2*(δ-t))*(Real.sqrt k*B*Real.exp (-(c/4)*k^(1/5:ℝ))) := by ring
      _ ≤ (2*δ)*(Real.sqrt k*B*Real.exp (-(c/4)*k^(1/5:ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hQR : ‖Q-R‖ < ε/2 := hinner a w ha hw hq hs
  calc
    _ = ‖(P-Q)+(Q-R)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖P-Q‖+‖Q-R‖ := norm_add_le _ _
    _ < ε := by linarith

#print axioms phiOscillationSaddle_gaussian_neighborhood_asymptotic

end Nuttall
