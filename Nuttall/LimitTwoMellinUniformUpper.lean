import Nuttall.LimitTwoMellinOscillation

/-! A time-range-independent bound for the whole local Gaussian
integral and the actual near-mode envelope. This independence avoids
a circular choice of the time interval in §12. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric MeasureTheory
open scoped Topology Interval ComplexConjugate

private theorem norm_intervalIntegral_gaussian_le {f : ℝ → ℂ} {d a κ C : ℝ}
    (hd : 0≤d) (ha : 0<a) (hκ : 0<κ) (hC : 0≤C)
    (H : ∀ y, |y|≤d → ‖f y‖≤ C*Real.exp (-(a*κ)*y^2)) :
    ‖∫ y in -d..d, f y‖≤C*Real.sqrt (Real.pi/κ)/Real.sqrt a := by
  let g (y : ℝ) := C*Real.exp (-(a*κ)*y^2)
  have hI : Integrable g := (integrable_exp_neg_mul_sq (mul_pos ha hκ)).const_mul C
  have HA : ∀ᵐ y ∂volume.restrict (Ioc (-d) d), ‖f y‖≤g y :=
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun y hy => H y (abs_le.mpr ⟨hy.1.le,hy.2⟩))
  have H₁ := norm_integral_le_of_norm_le hI.integrableOn HA
  have H₂ : ∫ y in Ioc (-d) d, g y ≤ ∫ y : ℝ, g y :=
    setIntegral_le_integral hI (Eventually.of_forall (fun y => mul_nonneg hC (Real.exp_pos _).le))
  rw [intervalIntegral.integral_of_le (by linarith only [hd])]
  refine (H₁.trans H₂).trans_eq ?_
  unfold g
  rw [integral_const_mul,integral_gaussian]
  have E : Real.pi/(a*κ)=(Real.pi/κ)/a := by ring
  rw [E,Real.sqrt_div (by positivity)]
  ring

/-- The constant in this Gaussian upper bound depends neither on T
nor on the near-mode cutoff chosen later. The interval in the local
coordinate and the threshold in q may depend on T. -/
theorem exists_mellinSaddleLocalIntegral_universal_bound :
    ∃ B > (0:ℝ), ∀ T : ℝ,
      ∃ d δ : ℝ, 0<d ∧ 0<δ ∧ δ≤mellinSaddleHeight/8 ∧ ∀ᶠ q : ℕ in atTop,
        ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
          ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, |x|≤1 →
            ∀ w∈closedBall mellinBaseUpperSaddle d, mellinPerturbedPhaseZ q t x w=0 →
              ‖mellinSaddleLocalIntegral q t x w δ‖ ≤ B/Real.sqrt (criticalWindowRadius q:ℝ) := by
  let κ := Real.pi^2/1024
  have hκ : 0<κ := by unfold κ; positivity [Real.pi_pos]
  obtain ⟨C,hC,HC⟩ := mellinLocalAmplitude_norm_le_eventually 1
  let B := C*Real.sqrt (Real.pi/κ)
  refine ⟨B,by unfold B; positivity [Real.pi_pos],?_⟩
  intro T
  obtain ⟨d₀,δ₀,M,hd₀,hδ₀,hM,HT⟩ := eventually_mellinLocalTaylor_fixed_of_RR T
  let d := min d₀ (mellinSaddleHeight/8)
  let δ := min δ₀ (mellinSaddleHeight/8)
  have h8 : 0<mellinSaddleHeight/8 := by positivity [mellinSaddleHeight_pos]
  have hd : 0<d := lt_min hd₀ h8
  have hδ : 0<δ := lt_min hδ₀ h8
  refine ⟨d,δ,hd,hδ,min_le_right ..,?_⟩
  filter_upwards [tendsto_criticalWindowRadius_atTop.eventually HC,HT,eventually_criticalFloor_bounds]
    with q HCq HTq HF r hr hRR t ht x hx w hw hs
  let a := criticalWindowRadius q
  let F := mellinPerturbedPhase q t x
  have ha : 0<(a:ℝ) := by exact_mod_cast
    (show 0<criticalWindowRadius q from zero_lt_one.trans_le HF.2.2.1)
  have HTw := (HTq r hr hRR t ht x w (closedBall_subset_closedBall (min_le_left ..) hw) hs).2
  unfold mellinSaddleLocalIntegral
  apply norm_intervalIntegral_gaussian_le hδ.le ha hκ hC.le
  intro y hy
  let z := w+(y:ℂ)*Complex.I
  have hzBall : z∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4) := by
    have hW : ‖w-mellinBaseUpperSaddle‖≤mellinSaddleHeight/8 := by rw [← dist_eq_norm]; exact (mem_closedBall.mp hw).trans (min_le_right ..)
    have hZ : ‖z-w‖≤mellinSaddleHeight/8 := by
      simpa [z,norm_mul,Complex.norm_real,Real.norm_eq_abs] using hy.trans (min_le_right ..)
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (by linarith only [hW,hZ])
  have hAmp := HCq z hzBall x hx
  have hF : (F z-F w).re≤-κ*y^2 := (HTw y (hy.trans (min_le_left ..))).2
  change ‖mellinLocalAmplitude a z x*Complex.exp ((a:ℂ)*(F z-F w))‖≤_
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  apply mul_le_mul hAmp (Real.exp_le_exp.mpr _) (Real.exp_pos _).le hC.le
  linarith only [mul_le_mul_of_nonneg_left hF ha.le]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_mellinSaddleLocalIntegral_universal_bound
