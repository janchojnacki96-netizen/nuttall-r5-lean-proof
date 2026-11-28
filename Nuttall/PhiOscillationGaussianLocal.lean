import Nuttall.PhiOscillationComplementGap
import Nuttall.PhiOscillationGaussianScale

namespace Nuttall

open Complex MeasureTheory Set Filter
open scoped Topology

/-- The uniform cubic remainder after multiplication of the phase by the order. -/
theorem phiOscillationSaddle_scaled_phase_error {a w : ℂ} {A W k v : ℝ}
    (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) (hk : 0 < k) (hv : |v| ≤ 1/2)
    (hcut : |v| ≤ k^(-2/5:ℝ)) (hs : a*w*exp w = -1) :
    ‖(k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ) -
      (phiOscillationAngularPhase a w 0-(1+w)*(v:ℂ)^2/2))‖ ≤
        (2*(A*Real.exp (W*Real.exp 1)+1))*k^(-1/5:ℝ) := by
  have hnorm : ‖(v:ℂ)‖ = |v| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have herr := phiOscillationSaddle_uniform_local_quadratic ha hw
    (show ‖(v:ℂ)‖ ≤ 1/2 by rwa [hnorm]) hs
  rw [hnorm] at herr
  have hC : 0 ≤ 2*(A*Real.exp (W*Real.exp 1)+1) := by
    have := (norm_nonneg a).trans ha
    positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  calc
    _ ≤ k*((2*(A*Real.exp (W*Real.exp 1)+1))*|v|^3) :=
      mul_le_mul_of_nonneg_left herr hk.le
    _ = (2*(A*Real.exp (W*Real.exp 1)+1))*(k*|v|^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (phiOscillation_cubic_cutoff hk hcut) hC

/-- The normalized exponential is uniformly suppressed in the part of the
saddle neighborhood outside the Gaussian cutoff. -/
theorem phiOscillationSaddle_outer_local_decay {a w : ℂ} {A W c k v : ℝ}
    (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) (hk : 0 < k) (hc : 0 ≤ c)
    (hv : |v| ≤ 1/2) (hcut : k^(-2/5:ℝ) ≤ |v|)
    (hs : a*w*exp w = -1) (hcurv : c ≤ (1+w).re)
    (hsmall : (2*(A*Real.exp (W*Real.exp 1)+1))*|v| ≤ c/4) :
    ‖exp ((k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ) -
      phiOscillationAngularPhase a w 0))‖ ≤ Real.exp (-(c/4)*k^(1/5:ℝ)) := by
  have hloss := phiOscillationSaddle_local_real_phase_loss ha hw hv hs hcurv hsmall
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_ofReal_mul, Complex.sub_re]
  calc
    _ ≤ k*(-((c/4)*v^2)) := mul_le_mul_of_nonneg_left (by linarith) hk.le
    _ = -(c/4)*(k*v^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonpos_left (phiOscillation_quadratic_cutoff hk hcut) (by linarith)

/-- A small complex error in the exponent changes the exponential by at most
twice the error times the modulus of the original exponential. -/
theorem phiOscillation_exp_perturbation {z e : ℂ} (he : ‖e‖ ≤ 1) :
    ‖exp (z+e) - exp z‖ ≤ (2*‖e‖)*Real.exp z.re := by
  rw [exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp, mul_comm (Real.exp z.re)]
  exact mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le he) (Real.exp_nonneg _)

/-- The modulus of a complex Gaussian is bounded by a real Gaussian with
any lower bound on the real curvature. -/
theorem phiOscillation_gaussian_norm_le {q : ℂ} {c x : ℝ} (hq : c ≤ q.re) :
    ‖exp (-(q/2)*(x:ℂ)^2)‖ ≤ Real.exp (-(c/2)*x^2) := by
  rw [norm_cexp_neg_mul_sq, Real.exp_le_exp, Complex.div_ofNat_re]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The error of truncating any Gaussian with real curvature at least c
is bounded by the same integrable real Gaussian tail. -/
theorem phiOscillation_gaussian_truncation_le {q : ℂ} {c T : ℝ}
    (hc : 0 < c) (hq : c ≤ q.re) :
    ‖(∫ x in Icc (-T) T, exp (-(q/2)*(x:ℂ)^2)) -
      ((2*(Real.pi:ℂ))/q)^(1/2:ℂ)‖ ≤
        ∫ x in (Icc (-T) T)ᶜ, Real.exp (-(c/2)*x^2) := by
  have hp : 0 < (q/2).re := by rw [Complex.div_ofNat_re]; linarith
  rw [← phiOscillation_gaussian_integral (hc.trans_le hq),
    ← neg_sub, norm_neg, ← setIntegral_compl measurableSet_Icc (integrable_cexp_neg_mul_sq hp)]
  apply MeasureTheory.norm_integral_le_of_norm_le
    (integrable_exp_neg_mul_sq (by positivity : 0 < c/2)).integrableOn
  exact Eventually.of_forall fun x => phiOscillation_gaussian_norm_le (x := x) hq

/-- The common tail bound tends to zero as the cutoff tends to infinity. -/
theorem phiOscillation_gaussian_tail_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => ∫ x in (Icc (-T) T)ᶜ, Real.exp (-(c/2)*x^2)) atTop (𝓝 0) := by
  have hempty : (⋂ T : ℝ, (Icc (-T) T)ᶜ) = (∅ : Set ℝ) := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_iInter.mp hx |x|) ⟨neg_abs_le x, le_abs_self x⟩
  have h := tendsto_setIntegral_of_antitone
    (s := fun T : ℝ => (Icc (-T) T)ᶜ)
    (f := fun x : ℝ => Real.exp (-(c/2)*x^2))
    (fun _ => measurableSet_Icc.compl)
    (fun _ _ h => compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg h) h))
    ⟨0, (integrable_exp_neg_mul_sq (by positivity : 0 < c/2)).integrableOn⟩
  simpa [hempty] using h

#print axioms phiOscillationSaddle_scaled_phase_error
#print axioms phiOscillationSaddle_outer_local_decay
#print axioms phiOscillation_exp_perturbation
#print axioms phiOscillation_gaussian_norm_le
#print axioms phiOscillation_gaussian_truncation_le
#print axioms phiOscillation_gaussian_tail_tendsto_zero

end Nuttall
