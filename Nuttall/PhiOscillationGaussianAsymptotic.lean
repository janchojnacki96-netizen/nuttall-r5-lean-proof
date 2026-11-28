import Nuttall.PhiOscillationGaussianRescale
import Nuttall.PhiOscillationAmplitude

namespace Nuttall

open Complex Filter MeasureTheory Set
open scoped Topology

/-- The normalized integral over the inner saddle window converges uniformly
to the full Gaussian with its leading theta prefactor. -/
theorem phiOscillationSaddle_inner_asymptotic {A W c ε : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, 0 < k ∧ ∀ a w : ℂ,
      ‖a‖ ≤ A → ‖w‖ ≤ W → c ≤ (1+w).re → a*w*exp w = -1 →
      ‖Real.sqrt k • (∫ v in -(k^(-2/5:ℝ))..k^(-2/5:ℝ),
        phiOscillationSaddleAmplitude k a w v * exp ((k:ℂ)*
          (phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))) -
        (2*a^2*exp (9*w/4))*((2*(Real.pi:ℂ))/(1+w))^(1/2:ℂ)‖ < ε := by
  let t (k : ℝ) := k^(-2/5:ℝ)
  let η (k : ℝ) := (2*(A*Real.exp (W*Real.exp 1)+1))*k^(-1/5:ℝ)
  let B := 2*A^2*Real.exp (9/4*W)
  let d (k : ℝ) := B*((9/4*W*t k)*Real.exp (9/4*W*t k)) +
      (3*A/k)*Real.exp (5/4*W)
  let tail (k : ℝ) := ∫ x in (Icc (-(k^(1/10:ℝ))) (k^(1/10:ℝ)))ᶜ,
    Real.exp (-(c/2)*x^2)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t, neg_div] using tendsto_rpow_neg_atTop (by norm_num : 0 < (2/5:ℝ))
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η, neg_div, mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/5:ℝ))).const_mul
      (2*(A*Real.exp (W*Real.exp 1)+1))
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := ht.const_mul (9/4*W)
    have hinv : Tendsto (fun k : ℝ => 3*A/k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (3*A)
    simpa [d] using ((h.mul (Real.continuous_exp.continuousAt.tendsto.comp h)).const_mul B).add
      (hinv.mul_const (Real.exp (5/4*W)))
  have htail : Tendsto tail atTop (𝓝 0) :=
    (phiOscillation_gaussian_tail_tendsto_zero hc).comp
      (tendsto_rpow_atTop (by norm_num : 0 < (1/10:ℝ)))
  have hfinal : Tendsto (fun k => (d k+(B+d k)*(2*η k))*Real.sqrt (Real.pi/(c/2)) +
      B*tail k) atTop (𝓝 0) := by
    simpa using ((hd.add ((hd.const_add B).mul (hη.const_mul 2))).mul_const
      (Real.sqrt (Real.pi/(c/2)))).add (htail.const_mul B)
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hη.eventually_lt_const zero_lt_one, hfinal.eventually_lt_const hε] with k hk htk hηk hfk
  refine ⟨hk, fun a w ha hw hq hs => ?_⟩
  have hm : ‖2*a^2*exp (9*w/4)‖ ≤ B := phiOscillationSaddle_amplitude_center_le ha hw
  have hd0 : 0 ≤ d k := by
    have ht0 : 0 ≤ t k := Real.rpow_nonneg hk.le _
    dsimp only [d, B]
    positivity
  exact (phiOscillationSaddle_inner_integral_le (amp := phiOscillationSaddleAmplitude k a w)
    ha hw hk hc hq hs htk.le hηk.le (by unfold phiOscillationSaddleAmplitude; fun_prop)
    hm hd0 (fun v hv => phiOscillationSaddle_amplitude_error ha hw hk hv)).trans_lt hfk

#print axioms phiOscillationSaddle_inner_asymptotic

end Nuttall
