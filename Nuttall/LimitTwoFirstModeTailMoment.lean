import Nuttall.LimitTwoFirstModeJetParts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Connect the physical first-mode tail iterates to the separated entries. -/

namespace Nuttall.LimitTwo

open Filter MeasureTheory Set
open scoped Topology

private def ExponentialTail (C : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ C ∧ Continuous f ∧ ∀ s ≥ 0, ‖f s‖ ≤ C * Real.exp (-s)

private theorem ExponentialTail.integrableOn {C : ℝ} {f : ℝ → ℝ}
    (h : ExponentialTail C f) (t : ℝ) : IntegrableOn f (Ici t) := by
  have h0 : IntegrableOn f (Ici (0 : ℝ)) := by
    refine (((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_neg_Ioi 0)).const_mul C).mono' h.2.1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact h.2.2 s hs
  have hc : IntegrableOn f (Icc (min t 0) 0) := h.2.1.integrableOn_Icc
  apply (integrableOn_union.mpr ⟨hc, h0⟩).mono_set
  intro s hs
  exact (le_total s 0).elim (fun hle => Or.inl ⟨(min_le_left _ _).trans hs, hle⟩)
    (fun hge => Or.inr hge)

private theorem ExponentialTail.tail {C : ℝ} {f : ℝ → ℝ}
    (h : ExponentialTail C f) : ExponentialTail C (tailIntegral f) := by
  refine ⟨h.1, ?_, ?_⟩
  · exact (show Differentiable ℝ (tailIntegral f) from fun t =>
      (tailIntegral_hasDerivAt h.2.1 h.integrableOn t).differentiableAt).continuous
  · intro t ht
    have hexp : IntegrableOn (fun s : ℝ => C * Real.exp (-s)) (Ici t) :=
      ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi t)).const_mul C
    have hm : ∀ᵐ s ∂volume.restrict (Ici t), ‖f s‖ ≤ C * Real.exp (-s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      exact h.2.2 s (ht.trans hs)
    calc
      ‖tailIntegral f t‖ ≤ ∫ s in Ici t, ‖f s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ici t, C * Real.exp (-s) :=
        integral_mono_ae (h.integrableOn t).norm hexp hm
      _ = _ := by rw [integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi]

private theorem ExponentialTail.iterate {C : ℝ} {f : ℝ → ℝ}
    (h : ExponentialTail C f) (m : ℕ) : ExponentialTail C (tailIterate f m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.tail

private theorem firstModeAuxJet_exponentialTail (j : ℕ) :
    ∃ C : ℝ, ExponentialTail C (firstModeSignedAuxJet j) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s ≥ 0, ‖firstModeSignedAuxJet j s‖ ≤ C * Real.exp (-s) := by
    exact ⟨_, fun s hs => auxiliaryWeightedSummand_le_exponential
      (auxiliaryDerivativePolynomial j) 1 hs⟩
  exact ⟨C, by simpa using (norm_nonneg _).trans (hC 0 le_rfl),
    firstModeSignedAuxJet_continuous j, hC⟩

private theorem phi_first_exponentialTail : ∃ C : ℝ, ExponentialTail C (W5.phiSummand 1) := by
  obtain ⟨C₀, h₀⟩ := firstModeAuxJet_exponentialTail 0
  obtain ⟨C₁, h₁⟩ := firstModeAuxJet_exponentialTail 1
  have hC₀ := h₀.1
  have hC₁ := h₁.1
  refine ⟨(C₀+C₁)/2, by positivity, ?_, ?_⟩
  · have H : W5.phiSummand 1 = fun t => (firstModeSignedAuxJet 1 t - firstModeSignedAuxJet 0 t)/2 :=
      funext (fun t => by linarith only [twice_phi_first_eq_auxJet_sub t])
    rw [H]
    exact (h₁.2.1.sub h₀.2.1).div_const _
  · intro s hs
    have H := twice_phi_first_eq_auxJet_sub s
    rw [show W5.phiSummand 1 s = (firstModeSignedAuxJet 1 s - firstModeSignedAuxJet 0 s)/2 by linarith,
      norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (norm_sub_le _ _).trans (by nlinarith only [h₀.2.2 s hs, h₁.2.2 s hs])

/-- The actual iterates of the first physical theta summand. -/
noncomputable def psiFirstMode (m : ℕ) : ℝ → ℝ :=
  tailIterate (W5.phiSummand 1) m

theorem psiFirstMode_succ_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (psiFirstMode (m+1)) (-psiFirstMode m t) t := by
  obtain ⟨C, hC⟩ := phi_first_exponentialTail
  exact tailIntegral_hasDerivAt (hC.iterate m).2.1 (hC.iterate m).integrableOn t

theorem iteratedDeriv_psiFirstMode {j m : ℕ} (hj : j ≤ m) (t : ℝ) :
    iteratedDeriv j (psiFirstMode m) t = (-1 : ℝ)^j * psiFirstMode (m-j) t := by
  induction j generalizing m t with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ m := by omega
    rw [iteratedDeriv_succ, funext (ih hj'),
      show m-j = (m-(j+1))+1 by omega,
      ((psiFirstMode_succ_hasDerivAt (m-(j+1)) t).const_mul ((-1 : ℝ)^j)).deriv, pow_succ]
    ring

private theorem twice_psiFirstMode_auxiliary (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    2 * psiFirstMode (j+1) t =
      tailIterate (firstModeSignedAuxJet 0) j t - tailIterate (firstModeSignedAuxJet 0) (j+1) t := by
  induction j generalizing t with
  | zero =>
    change 2 * tailIntegral (W5.phiSummand 1) t =
      firstModeSignedAuxJet 0 t - tailIntegral (firstModeSignedAuxJet 0) t
    unfold tailIntegral
    rw [← integral_const_mul]
    simp_rw [twice_phi_first_eq_auxJet_sub]
    obtain ⟨C₀, h₀⟩ := firstModeAuxJet_exponentialTail 0
    obtain ⟨C₁, h₁⟩ := firstModeAuxJet_exponentialTail 1
    rw [integral_sub (h₁.integrableOn t) (h₀.integrableOn t), firstMode_integral_signedAuxJet_succ 0 ht]
  | succ j ih =>
    obtain ⟨C, h⟩ := firstModeAuxJet_exponentialTail 0
    have H : (∫ s in Ici t, 2 * psiFirstMode (j+1) s) =
        ∫ s in Ici t, tailIterate (firstModeSignedAuxJet 0) j s -
          tailIterate (firstModeSignedAuxJet 0) (j+1) s := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro s hs
      exact ih s (ht.trans hs)
    rw [integral_const_mul,
      integral_sub ((h.iterate j).integrableOn t) ((h.iterate (j+1)).integrableOn t)] at H
    exact H

private theorem integrate_interval_sub_pow (j : ℕ) {t s : ℝ} (hts : t ≤ s) :
    (∫ u in Icc t s, (s-u)^j) = (s-t)^(j+1) / (j+1 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hts]
  rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x^j) s, sub_self]
  simp [integral_pow]

/-- Fubini on a triangular domain, for any exponentially bounded input. -/
private theorem integrate_tail_triangle {C : ℝ} {f : ℝ → ℝ}
    (h : ExponentialTail C f) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in Ici t, ∫ s in Ici u, (s-u)^j * f s) =
      (∫ s in Ici t, (s-t)^(j+1) * f s) / (j+1 : ℝ) := by
  let μ := volume.restrict (Ici t)
  let F (u s : ℝ) := (Ici u).indicator (fun y => (y-u)^j * f y) s
  have hF : Measurable (Function.uncurry F) := by
    have e : Function.uncurry F = {z : ℝ × ℝ | z.1 ≤ z.2}.indicator
        (fun z : ℝ × ℝ => (z.2-z.1)^j * f z.2) := by
      funext z
      by_cases hz : z.1 ≤ z.2 <;> simp [Function.uncurry, F, indicator_apply, hz]
    rw [e]
    exact (((continuous_snd.sub continuous_fst).pow j).mul
      (h.2.1.comp continuous_snd)).measurable.indicator measurableSet_le'
  have h₀ : Integrable (fun u : ℝ => Real.exp (-(1/2 : ℝ)*u)) μ := by
    simpa only [μ, IntegrableOn, pow_zero, one_mul] using (polynomial_exp_integrable 0 ht)
  have hbig : Integrable (fun z : ℝ × ℝ => Real.exp (-(1/2 : ℝ)*z.1) *
      (C * (z.2^j * Real.exp (-(1/2 : ℝ)*z.2)))) (μ.prod μ) :=
    h₀.mul_prod ((polynomial_exp_integrable j ht).const_mul C)
  have hmem : ∀ᵐ z ∂μ.prod μ, z ∈ Ici t ×ˢ Ici t := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ici.prod measurableSet_Ici)).2
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact ⟨hu, hs⟩
  have hInt : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hbig.mono' hF.aestronglyMeasurable ?_
    filter_upwards [hmem] with z hz
    have hu : 0 ≤ z.1 := ht.trans hz.1
    have hs : 0 ≤ z.2 := ht.trans hz.2
    change ‖F z.1 z.2‖ ≤ _
    by_cases hz' : z.1 ≤ z.2
    · have hp : (z.2-z.1)^j ≤ z.2^j :=
        pow_le_pow_left₀ (sub_nonneg.mpr hz') (sub_le_self _ hu) _
      have he : Real.exp (-z.2) ≤
          Real.exp (-(1/2 : ℝ)*z.1) * Real.exp (-(1/2 : ℝ)*z.2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      dsimp only [F]
      rw [indicator_of_mem (show z.2 ∈ Ici z.1 from hz'), norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hz') _)]
      calc
        _ ≤ z.2^j * (C * Real.exp (-z.2)) :=
          mul_le_mul hp (h.2.2 z.2 hs) (norm_nonneg _) (by positivity)
        _ ≤ z.2^j * (C * (Real.exp (-(1/2 : ℝ)*z.1) * Real.exp (-(1/2 : ℝ)*z.2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h.1) (by positivity)
        _ = _ := by ring
    · dsimp only [F]
      rw [indicator_of_notMem (show z.2 ∉ Ici z.1 from hz'), norm_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg h.1 (mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le))
  have hleft : (∫ u, ∫ s, F u s ∂μ ∂μ) =
      ∫ u in Ici t, ∫ s in Ici u, (s-u)^j * f s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    dsimp only [F]
    rw [integral_indicator measurableSet_Ici]
    change (∫ s, (s-u)^j * f s ∂(volume.restrict (Ici t)).restrict (Ici u)) = _
    rw [Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hu)]
  have hright : (∫ s, ∫ u, F u s ∂μ ∂μ) =
      ∫ s in Ici t, ((s-t)^(j+1) * f s) / (j+1 : ℝ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have he : (fun u => F u s) = (Iic s).indicator (fun u => (s-u)^j * f s) := by
      funext u
      by_cases hu : u ≤ s <;> simp [F, indicator_apply, hu]
    rw [he, integral_indicator measurableSet_Iic]
    change (∫ u, (s-u)^j * f s ∂(volume.restrict (Ici t)).restrict (Iic s)) = _
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ici_inter_Iic, integral_mul_const,
      integrate_interval_sub_pow j hs]
    ring
  calc
    _ = ∫ u, ∫ s, F u s ∂μ ∂μ := hleft.symm
    _ = ∫ s, ∫ u, F u s ∂μ ∂μ := integral_integral_swap hInt
    _ = _ := hright.trans (integral_div _ _)

private theorem tailIterate_exp_eq_power_moment {C : ℝ} {f : ℝ → ℝ}
    (h : ExponentialTail C f) (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    tailIterate f (j+1) t = (∫ s in Ici t, (s-t)^j * f s) / (j.factorial : ℝ) := by
  induction j generalizing t with
  | zero => simp [tailIterate, tailIntegral]
  | succ j ih =>
    change (∫ u in Ici t, tailIterate f (j+1) u) = _
    have H : (∫ u in Ici t, tailIterate f (j+1) u) =
        ∫ u in Ici t, (∫ s in Ici u, (s-u)^j * f s) / (j.factorial : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro u hu
      exact ih u (ht.trans hu)
    rw [H, integral_div, integrate_tail_triangle h j ht, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, div_div]

theorem firstModeSeparatedEntry_zero_eq_twice_tail (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    firstModeSeparatedEntry k 0 t = 2 * psiFirstMode (k+2) t := by
  obtain ⟨C, h⟩ := firstModeAuxJet_exponentialTail 0
  rw [twice_psiFirstMode_auxiliary (k+1) t ht,
    tailIterate_exp_eq_power_moment h k t ht, tailIterate_exp_eq_power_moment h (k+1) t ht]
  unfold firstModeSeparatedEntry
  simp only [tailMomentWeight, sub_mul, div_mul_eq_mul_div]
  rw [integral_sub ((firstMode_power_pair_integrable k 0 ht).div_const _)
    ((firstMode_power_pair_integrable (k+1) 0 ht).div_const _), integral_div, integral_div]

/-- Every separated matrix entry in the critical and fixed-deficit models
is twice the corresponding actual first-mode tail iterate. -/
theorem firstModeSeparatedEntry_eq_twice_tail {k j : ℕ} (hj : j ≤ k+2) {t : ℝ} (ht : 0 ≤ t) :
    firstModeSeparatedEntry k j t = 2 * psiFirstMode (k+2-j) t := by
  by_cases h : j ≤ k
  · rw [firstModeSeparatedEntry_reduce h ht, firstModeSeparatedEntry_zero_eq_twice_tail _ ht,
      show k-j+2 = k+2-j by omega]
  · have hh : j = k+1 ∨ j = k+2 := by omega
    rcases hh with rfl | rfl
    · rw [firstModeSeparatedEntry_deficit_one k ht, show k+2-(k+1) = 1 by omega]
      rfl
    · rw [firstModeSeparatedEntry_deficit_two k ht, Nat.sub_self]
      rfl

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.iteratedDeriv_psiFirstMode
#print axioms Nuttall.LimitTwo.firstModeSeparatedEntry_eq_twice_tail
