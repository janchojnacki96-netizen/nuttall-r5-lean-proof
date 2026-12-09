import Nuttall.LimitTwoMellinCriticalModeSplit
import Nuttall.LimitTwoMellinRemainderScale

/-! Combine the exact physical finite near-mode split with all
three prior remainder estimates, relative to the true saddle. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped BigOperators Topology

/-- For any fixed positive near-mode cutoff, the entire actual
critical-family remainder is negligible relative to the principal
saddle, after separately shrinking the principal x-window. -/
theorem eventually_criticalFamily_relative_near_remainder_of_RR
    {t₀ T cutoff ε : ℝ} (ht₀ : 0<t₀) (ht : t₀≤T)
    (hcutoff : 0<cutoff) (hε : 0<ε) :
    ∃ d > (0:ℝ), ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Icc t₀ T,
          let a := criticalWindowRadius q
          ∀ S : Finset ℕ, (∀ n : ℕ, n∈S ↔
            0<n ∧ |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t|<cutoff) →
          ∀ x : ℝ, |x|≤d → ∀ w∈closedBall mellinBaseUpperSaddle d,
            |criticalFamily (2*q) q a t -
              (∑ n∈S, maskedNearThetaMode (Finset.range (q+1)) q a n t cutoff)| ≤
                ε*Real.sqrt (a:ℝ)*‖mellinSaddleFactor q t x w‖ := by
  obtain ⟨CF,η,hCF,hη,HF⟩ := exists_eventually_actual_far_theta_weighted_sum_le_exp_decay ht₀ ht hcutoff
  let γ := min η (1/16)
  let C := CF+4
  have hγ : 0<γ := lt_min hη (by norm_num)
  have hC : 0<C := by unfold C; positivity
  obtain ⟨d,D,hd,hD,Hscale⟩ := eventually_criticalDerivativeAmplitude_exp_small_on_actual_peak_of_RR T γ hγ
  let F := fun a : ℝ => C*D*Real.exp (-(γ/2)*a)
  have Hf : Tendsto F atTop (𝓝 0) := by
    unfold F
    have Hmul : Tendsto (fun a : ℝ => -(γ/2)*a) atTop atBot := by
      simpa only [pow_one] using (tendsto_neg_const_mul_pow_atTop (n:=1) (by decide) (neg_lt_zero.mpr (half_pos hγ)))
    exact (by simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp Hmul).const_mul (C*D))
  have Hsmall : ∀ᶠ q : ℕ in atTop, C*D*Real.exp (-(γ/2)*(criticalWindowRadius q:ℝ))≤ε :=
    by
      have HH := Hf.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp tendsto_criticalWindowRadius_atTop)
      exact HH.eventually (Iic_mem_nhds hε)
  refine ⟨d,hd,?_⟩
  filter_upwards [HF,thetaDifferentialTailAbs_exp_decay_eventually_of_RR ht₀ ht,
    thetaIntegratedCorrectionAbs_superexp_eventually_of_RR T,
    eventually_criticalWindowRadius_le,eventually_differential_floor_bounds,
    eventually_criticalFloor_bounds,Hscale,Hsmall]
    with q HFq HD HI Ha HB HFloor HS Hsmall_q r hr hRR t ht' a S hS x hx w hw
  let B := farModeCutoff q
  let A := criticalDerivativeAmplitude a
  let E := |criticalFamily (2*q) q a t -
    (∑ n∈S, maskedNearThetaMode (Finset.range (q+1)) q a n t cutoff)|
  let V := ‖mellinSaddleFactor q t x w‖
  have hA : 0≤A := by unfold A criticalDerivativeAmplitude; positivity [Real.pi_pos]
  have haR : (a:ℝ)≤q := by exact_mod_cast Ha
  have htI : t∈Ioc (0:ℝ) T := ⟨ht₀.trans_le ht'.1,ht'.2⟩
  have hB : B≤a := by have H := HB.2.1; change 2*B≤a at H; omega
  have HFb := (HFq r hr hRR t ht' (Finset.range (B+1))
    (fun l hl => Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).2.2
  have HDb := (HD r hr hRR t ht').2
  have HIb := HI r hr hRR t htI
  have H_F : |∑ l∈Finset.range (B+1), thetaDifferentialCoefficient q t l*
      (∑' n, farThetaDerivativeSigned a (a-l) t cutoff n)| ≤
        CF*A*Real.exp (-γ*(a:ℝ)) := by
    refine HFb.trans ?_
    change CF*((a:ℝ)*Real.sqrt (a:ℝ))*(a.factorial:ℝ)*(Real.pi/8)⁻¹^a*
      Real.exp (-η*(a:ℝ))≤_
    have H_exp : Real.exp (-η*(a:ℝ))≤Real.exp (-γ*(a:ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (by positivity))
    have HE : CF*((a:ℝ)*Real.sqrt (a:ℝ))*(a.factorial:ℝ)*(Real.pi/8)⁻¹^a=CF*A := by
      unfold A criticalDerivativeAmplitude
      ring
    rw [HE]
    exact mul_le_mul_of_nonneg_left H_exp (mul_nonneg hCF.le hA)
  have H_D : thetaDifferentialTailAbs q a B t≤A*Real.exp (-γ*(a:ℝ)) := by
    refine HDb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    have J := mul_le_mul_of_nonneg_right (min_le_right η (1/16)) (show 0≤(a:ℝ) by positivity)
    linarith only [haR,J]
  have H_I : thetaIntegratedCorrectionAbs q a t≤A*Real.exp (-γ*(a:ℝ)) := by
    refine HIb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
    have J := mul_le_mul_of_nonneg_right (min_le_right η (1/16)) (show 0≤(a:ℝ) by positivity)
    have H := mul_le_mul_of_nonneg_left HFloor.2.1 (show 0≤(q:ℝ) by positivity)
    linarith only [haR,J,H]
  have H : E≤C*A*Real.exp (-γ*(a:ℝ)) := by
    have Htrue := abs_criticalFamily_sub_finite_near_le hRR (by omega) htI.1 hB Ha hS
    change E≤_ at Htrue
    have J := add_le_add (add_le_add H_F (mul_le_mul_of_nonneg_left H_D (by norm_num : 0≤(2:ℝ))))
      (mul_le_mul_of_nonneg_left H_I (by norm_num : 0≤(2:ℝ)))
    exact (Htrue.trans J).trans_eq (by unfold C; ring)
  have HR := HS r hr hRR t htI x hx w hw
  change E≤ε*Real.sqrt (a:ℝ)*V
  calc
    _ ≤ C*(A*Real.exp (-γ*(a:ℝ))) := H.trans_eq (by ring)
    _ ≤ C*(D*Real.exp (-(γ/2)*(a:ℝ))*Real.sqrt (a:ℝ)*V) :=
      mul_le_mul_of_nonneg_left HR hC.le
    _ = (C*D*Real.exp (-(γ/2)*(a:ℝ)))*Real.sqrt (a:ℝ)*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Hsmall_q (by positivity)) (norm_nonneg _)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_criticalFamily_relative_near_remainder_of_RR
