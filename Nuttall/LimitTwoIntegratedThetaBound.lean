import Nuttall.PhiPowerMoments
import Nuttall.PointWitnessRealTail
import Nuttall.LimitTwoTailEnvelope
import Nuttall.LimitTwoExpTails

/-! A logarithmic bound for the actual iterated theta integrals used in §10.1. -/

namespace Nuttall.LimitTwo

open Set MeasureTheory

theorem phi_le_double_exp_simple {s : ℝ} (hs : 0 ≤ s) :
    W5.Phi s ≤ 32 * Real.exp (-Real.exp (4 * s)) := by
  refine (phi_le_witness_doubleExp hs).trans ?_
  gcongr
  have H := Real.add_one_le_exp (4*s)
  nlinarith [Real.pi_gt_three, Real.exp_pos (4*s),
    mul_nonneg (sub_nonneg.mpr (le_of_lt Real.pi_gt_three)) (Real.exp_pos (4*s)).le]

private theorem pow_shift_exp (j : ℕ) {L v : ℝ} (hL : 0 < L) (hv : 0 ≤ v) :
    (L + v) ^ j ≤ L ^ j * Real.exp ((j : ℝ) / L * v) := by
  have hp : 0 < 1 + v / L := by positivity
  have h1 : (1 + v / L)^j ≤ Real.exp ((j : ℝ) / L * v) := by
    rw [← Real.exp_log hp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have H := Real.log_le_sub_one_of_pos hp
    calc
      _ ≤ (j : ℝ) * (v / L) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith
      _ = _ := by ring
  calc
    _ = L ^ j * (1 + v / L)^j := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Explicit tail majorant beyond the cutoff t+L. -/
theorem phi_weighted_far_bound (j : ℕ) {t L s : ℝ}
    (ht : 0 ≤ t) (hL : 0 < L) (hs : t + L ≤ s)
    (hscale : (j : ℝ) / L + 1 ≤ 4 * Real.exp (4 * L)) :
    (s - t)^j * W5.Phi s ≤
      (32 * L ^ j * Real.exp (-Real.exp (4 * L))) * Real.exp (-(s - (t + L))) := by
  let v := s - (t + L)
  have hv : 0 ≤ v := sub_nonneg.mpr hs
  have hs0 : 0 ≤ s := (by linarith : 0 ≤ t + L).trans hs
  have hpow : (s-t)^j ≤ L ^ j * Real.exp ((j : ℝ) / L * v) := by
    rw [show s-t = L+v by dsimp [v]; ring]
    exact pow_shift_exp j hL hv
  have he : Real.exp (4 * L) * (1 + 4*v) ≤ Real.exp (4*s) := by
    calc
      _ ≤ Real.exp (4 * L) * Real.exp (4*v) := by
        gcongr
        linarith [Real.add_one_le_exp (4*v)]
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [v]
        linarith
  calc
    _ ≤ (L ^ j * Real.exp ((j : ℝ) / L * v)) *
        (32 * Real.exp (-Real.exp (4*s))) :=
      mul_le_mul hpow (phi_le_double_exp_simple hs0) (W5.Phi_pos s hs0).le (by positivity)
    _ = (32 * L ^ j) * Real.exp ((j : ℝ) / L * v - Real.exp (4*s)) := by
      rw [Real.exp_sub]
      simp only [Real.exp_neg, div_eq_mul_inv]
      ring
    _ ≤ (32 * L ^ j) * Real.exp (-Real.exp (4*L) + -v) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hscale) hv]
    _ = _ := by rw [Real.exp_add]; ring

/-- This is the §10.1 moment bound with explicit cutoff hypotheses. -/
theorem psi_succ_le_log_cutoff (j : ℕ) {t L : ℝ} (ht : 0 ≤ t) (hL : 0 < L)
    (hscale : (j : ℝ) / L + 1 ≤ 4 * Real.exp (4 * L))
    (hsmall : (j+1 : ℝ) * Real.exp (-Real.exp (4 * L)) ≤ L) :
    psi (j+1) t ≤ 64 * L^(j+1) / ((j+1).factorial : ℝ) := by
  let B := t + L
  let f := fun s : ℝ => (s-t)^j * W5.Phi s
  let M := 32 * L ^ j * Real.exp (-Real.exp (4 * L))
  have hB : t ≤ B := by dsimp [B]; linarith
  have hcont : Continuous f := by
    exact (by fun_prop : Continuous (fun s : ℝ => (s-t)^j)).mul W5.Phi_differentiable.continuous
  have hIcc : IntegrableOn f (Icc t B) := hcont.integrableOn_Icc
  have hM : IntegrableOn (fun s => M * Real.exp (-(s-B))) (Ioi B) := by
    have E (u : ℝ) : Real.exp (-(u-B)) = Real.exp B * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [E]
    exact ((integrableOn_exp_neg_Ioi B).const_mul _).const_mul _
  have hdom (s : ℝ) (hs : s ∈ Ioi B) : f s ≤ M * Real.exp (-(s-B)) :=
    phi_weighted_far_bound j ht hL hs.le hscale
  have hIoi : IntegrableOn f (Ioi B) := by
    refine hM.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hts : t ≤ s := hB.trans hs.le
    have hf : 0 ≤ f s :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hts) _) (W5.Phi_pos s (ht.trans hts)).le
    simpa [Real.norm_eq_abs, abs_of_nonneg hf] using hdom s hs
  have hhead : (∫ s in Icc t B, f s) ≤ 32 * L^(j+1) / (j+1 : ℝ) := by
    have hcp : Continuous (fun s : ℝ => 32 * (s-t)^j) := by fun_prop
    calc
      _ ≤ ∫ s in Icc t B, 32 * (s-t)^j := by
        apply setIntegral_mono_on hIcc hcp.integrableOn_Icc measurableSet_Icc
        intro s hs
        have hPhi := phi_le_double_exp_simple (ht.trans hs.1)
        have h32 : W5.Phi s ≤ 32 := hPhi.trans (by
          have hd : Real.exp (-Real.exp (4*s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)
          linarith)
        change (s-t)^j * W5.Phi s ≤ _
        rw [mul_comm (32 : ℝ)]
        exact mul_le_mul_of_nonneg_left h32 (pow_nonneg (sub_nonneg.mpr hs.1) _)
      _ = _ := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB]
        rw [show (fun s : ℝ => (s-t)^j) = fun s => (s + -t)^j by
          funext s; rw [sub_eq_add_neg], intervalIntegral.integral_comp_add_right (f := fun s : ℝ => s^j)]
        simp [B, integral_pow, div_eq_mul_inv]
        ring
  have htail : (∫ s in Ioi B, f s) ≤ M := by
    refine (setIntegral_mono_on hIoi hM measurableSet_Ioi hdom).trans_eq ?_
    rw [integral_const_mul, show (∫ s in Ioi B, Real.exp (-(s-B))) =
        (∫ s in Ioi B, Real.exp (-(1:ℝ)*(s-B))) by simp,
      integral_exp_affine_tail B 1 (by norm_num)]
    simp
  have htail' : M ≤ 32 * L^(j+1) / (j+1 : ℝ) := by
    rw [le_div_iff₀ (by positivity), pow_succ]
    dsimp [M]
    calc
      _ = (32 * L^j) * ((j+1 : ℝ) * Real.exp (-Real.exp (4*L))) := by ring
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hdis : Disjoint (Icc t B) (Ioi B) :=
    Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge hx.2) hy)
  rw [psi_succ_eq_phi_power_moment j t ht]
  change (∫ s in Ici t, f s) / (j.factorial : ℝ) ≤ _
  rw [show Ici t = Icc t B ∪ Ioi B by exact (Icc_union_Ioi_eq_Ici hB).symm,
    setIntegral_union hdis measurableSet_Ioi hIcc hIoi,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have htotal := add_le_add hhead (htail.trans htail')
  exact htotal.trans_eq (by ring)

/-- The actual iterated tail integral bound in the manuscript for 1 ≤ k ≤ q. -/
theorem psi_abs_le_log_pow_factorial {q k : ℕ} (hk : 0 < k) (hkq : k ≤ q)
    (hL : 1 ≤ Real.log (q : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    |psi k t| ≤ 64 * (Real.log (q : ℝ))^k / (k.factorial : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hL0 : 0 < Real.log (q : ℝ) := zero_lt_one.trans_le hL
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (hk.trans_le hkq)
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hq
  have hq4 : (q : ℝ) ≤ (q : ℝ)^4 := by
    simpa using pow_le_pow_right₀ hq (by decide : 1 ≤ (4 : ℕ))
  have he : Real.exp (4 * Real.log (q : ℝ)) = (q : ℝ)^4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hq0]
  have hj : (j : ℝ) + 1 ≤ q := by exact_mod_cast hkq
  have hscale : (j : ℝ) / Real.log (q : ℝ) + 1 ≤ 4 * (q : ℝ)^4 := by
    have hh : (j : ℝ) / Real.log (q : ℝ) ≤ j := by
      rw [div_le_iff₀ hL0]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hL
    nlinarith
  have hsmall : ((j : ℝ)+1) * Real.exp (-(q : ℝ)^4) ≤ Real.log (q : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    refine (div_le_one (Real.exp_pos _)).mpr ?_ |>.trans hL
    linarith [Real.add_one_le_exp ((q : ℝ)^4)]
  have hn : 0 ≤ psi (j+1) t := by
    rw [psi_succ_eq_phi_power_moment j t ht]
    apply div_nonneg _ (by positivity)
    apply setIntegral_nonneg measurableSet_Ici
    intro s hs
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hs) _) (W5.Phi_pos s (ht.trans hs)).le
  rw [abs_of_nonneg hn]
  exact psi_succ_le_log_cutoff j ht hL0 (he ▸ hscale) (he ▸ hsmall)

/-- §10.1 for the true integrated kernel, conditional only on the indicated
coefficient bound and size of the logarithmic cutoff. -/
theorem integrated_theta_terms_le_exp {E K : ℝ} (hE : 0 ≤ E) (hK : 0 ≤ K)
    (a q : ℕ) (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) (hL : 1 ≤ Real.log (q : ℝ))
    (hS : ∀ k ∈ S, 0 < k ∧ k ≤ q) (c : ℕ → ℝ)
    (hc : ∀ k ∈ S, |c k| ≤ E * K^(a+k) / ((a+k).factorial : ℝ)) :
    ∑ k ∈ S, |c k * psi k t| ≤ 64 * E * K^a / (a.factorial : ℝ) *
      Real.exp (2 * Real.sqrt (K * Real.log (q : ℝ))) :=
  integral_terms_le_exp (by norm_num) hE hK (zero_le_one.trans hL) a S c (fun k => psi k t)
    hc (fun k hk => psi_abs_le_log_pow_factorial (hS k hk).1 (hS k hk).2 hL ht)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.psi_succ_le_log_cutoff
#print axioms Nuttall.LimitTwo.psi_abs_le_log_pow_factorial
#print axioms Nuttall.LimitTwo.integrated_theta_terms_le_exp
