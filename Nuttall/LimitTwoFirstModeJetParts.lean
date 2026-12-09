import Nuttall.LimitTwoTodaFirstAndreief
import Nuttall.MomentWeightCalculus

/-!
Entrywise integration by parts for the actual first theta summand, including
the nonzero boundary at the two fixed deficits. No sign hypothesis is needed.
-/

namespace Nuttall.LimitTwo

open Filter MeasureTheory Set
open scoped Topology

theorem firstModeSignedAuxJet_zero (t : ℝ) :
    firstModeSignedAuxJet 0 t = auxiliarySummand 1 t := by
  simp [firstModeSignedAuxJet, auxiliaryDerivativePolynomial, auxiliaryWeightedSummand]

theorem firstModeSignedAuxJet_hasDerivAt (j : ℕ) (t : ℝ) :
    HasDerivAt (firstModeSignedAuxJet j) (-firstModeSignedAuxJet (j+1) t) t :=
  auxiliary_polynomial_summand_hasDerivAt j 1 t

theorem firstModeSignedAuxJet_continuous (j : ℕ) : Continuous (firstModeSignedAuxJet j) :=
  (show Differentiable ℝ (firstModeSignedAuxJet j) from fun s =>
    (firstModeSignedAuxJet_hasDerivAt j s).differentiableAt).continuous

theorem twice_phi_first_eq_auxJet_sub (t : ℝ) :
    2 * W5.phiSummand 1 t = firstModeSignedAuxJet 1 t - firstModeSignedAuxJet 0 t := by
  have hj := (firstModeSignedAuxJet_hasDerivAt 0 t).deriv
  rw [funext firstModeSignedAuxJet_zero] at hj
  rw [firstModeSignedAuxJet_zero, twice_phiSummand_eq_neg_deriv_add, hj]
  ring

private theorem firstMode_power_mul_auxJet_tendsto_zero (k j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s => (s-t)^k * firstModeSignedAuxJet j s) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s ≥ 0, ‖firstModeSignedAuxJet j s‖ ≤ C * Real.exp (-s) := by
    exact ⟨_, fun s hs => auxiliaryWeightedSummand_le_exponential
      (auxiliaryDerivativePolynomial j) 1 hs⟩
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : Tendsto (fun s : ℝ => s^k * Real.exp (-s) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).mul_const C
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs) _)]
  calc
    _ ≤ (s-t)^k * (C * Real.exp (-s)) :=
      mul_le_mul_of_nonneg_left (hC s (ht.trans hs)) (pow_nonneg (sub_nonneg.mpr hs) _)
    _ ≤ s^k * (C * Real.exp (-s)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs) (sub_le_self _ ht) _)
        (by positivity)
    _ = _ := by ring

private theorem firstMode_weight_mul_auxJet_tendsto_zero (k j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s => tailMomentWeight k (s-t) * firstModeSignedAuxJet j s) atTop (𝓝 0) := by
  have h₀ := (firstMode_power_mul_auxJet_tendsto_zero k j ht).div_const (k.factorial : ℝ)
  have h₁ := (firstMode_power_mul_auxJet_tendsto_zero (k+1) j ht).div_const ((k+1).factorial : ℝ)
  simpa only [tailMomentWeight, sub_mul, div_mul_eq_mul_div, zero_div, sub_zero] using h₀.sub h₁

/-- An entry of the separated first-mode moment determinant. -/
noncomputable def firstModeSeparatedEntry (k j : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Ici t, tailMomentWeight k (s-t) * firstModeSignedAuxJet j s

/-- A positive weight index gives no contribution at the lower endpoint. -/
theorem firstModeSeparatedEntry_succ_succ (k j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    firstModeSeparatedEntry (k+1) (j+1) t = firstModeSeparatedEntry k j t := by
  let u := fun s => tailMomentWeight (k+1) (s-t)
  let u' := fun s => tailMomentWeight k (s-t)
  let v := firstModeSignedAuxJet j
  let v' := fun s => -firstModeSignedAuxJet (j+1) s
  have hu (s : ℝ) : HasDerivAt u (u' s) s := by
    simpa only [u, u', Function.comp_def, id_eq, mul_one] using
      (tailMomentWeight_succ_hasDerivAt k (s-t)).comp s ((hasDerivAt_id s).sub_const t)
  have hb : Tendsto (u * v) (𝓝[>] t) (𝓝 0) := by
    have hc : Continuous u := (show Differentiable ℝ u from fun s => (hu s).differentiableAt).continuous
    have h := (hc.mul (firstModeSignedAuxJet_continuous j)).continuousAt (x := t)
    have hz : u t * v t = 0 := by simp [u, tailMomentWeight_succ_zero]
    change Tendsto (u * v) (𝓝 t) (𝓝 (u t * v t)) at h
    rw [hz] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hi : IntegrableOn (u * v') (Ioi t) := by
    have e : u * v' = -(fun s => tailMomentWeight (k+1) (s-t) * firstModeSignedAuxJet (j+1) s) := by
      funext s
      simp only [u, v', Pi.mul_apply, Pi.neg_apply, mul_neg]
    rw [e]
    exact ((firstMode_weight_pair_integrable (k+1) (j+1) ht).mono_set Ioi_subset_Ici_self).neg
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun s _ => hu s) (fun s _ => firstModeSignedAuxJet_hasDerivAt j s) hi
    ((firstMode_weight_pair_integrable k j ht).mono_set Ioi_subset_Ici_self)
    hb (firstMode_weight_mul_auxJet_tendsto_zero (k+1) j ht)
  simp only [u, u', v, v', mul_neg, integral_neg, sub_zero, zero_sub, neg_inj] at hparts
  simpa only [firstModeSeparatedEntry, integral_Ici_eq_integral_Ioi] using hparts

/-- The order-zero weight has nonzero boundary value one and derivative -1.
This is the step needed below m = 2p in the first-mode model. -/
theorem firstModeSeparatedEntry_zero_succ (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    firstModeSeparatedEntry 0 (j+1) t =
      firstModeSignedAuxJet j t - ∫ s in Ici t, firstModeSignedAuxJet j s := by
  let u := fun s => tailMomentWeight 0 (s-t)
  let v := firstModeSignedAuxJet j
  let v' := fun s => -firstModeSignedAuxJet (j+1) s
  have hu (s : ℝ) : HasDerivAt u (-1) s := by
    have hfun : u = fun x => 1 - (x-t) := by
      funext x
      simp [u, tailMomentWeight]
    rw [hfun]
    exact ((hasDerivAt_id s).sub_const t).const_sub 1
  have hb : Tendsto (u * v) (𝓝[>] t) (𝓝 (v t)) := by
    have hc : Continuous u := (show Differentiable ℝ u from fun s => (hu s).differentiableAt).continuous
    have h := (hc.mul (firstModeSignedAuxJet_continuous j)).continuousAt (x := t)
    have hz : u t * v t = v t := by simp [u, tailMomentWeight]
    change Tendsto (u * v) (𝓝 t) (𝓝 (u t * v t)) at h
    rw [hz] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hi : IntegrableOn (u * v') (Ioi t) := by
    have e : u * v' = -(fun s => tailMomentWeight 0 (s-t) * firstModeSignedAuxJet (j+1) s) := by
      funext s
      simp only [u, v', Pi.mul_apply, Pi.neg_apply, mul_neg]
    rw [e]
    exact ((firstMode_weight_pair_integrable 0 (j+1) ht).mono_set Ioi_subset_Ici_self).neg
  have hj : IntegrableOn (firstModeSignedAuxJet j) (Ioi t) := by
    simpa only [pow_zero, one_mul] using
      (firstMode_power_pair_integrable 0 j ht).mono_set Ioi_subset_Ici_self
  have hh : IntegrableOn ((fun _ : ℝ => (-1 : ℝ)) * v) (Ioi t) := by
    have e : (fun _ : ℝ => (-1 : ℝ)) * v = -firstModeSignedAuxJet j := by
      funext s
      simp only [Pi.mul_apply, Pi.neg_apply, neg_one_mul, v]
    rw [e]
    exact hj.neg
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun s _ => hu s) (fun s _ => firstModeSignedAuxJet_hasDerivAt j s) hi hh
    hb (firstMode_weight_mul_auxJet_tendsto_zero 0 j ht)
  have hEq : firstModeSeparatedEntry 0 (j+1) t =
      v t - ∫ s in Ici t, v s := by
    simp only [u, v', mul_neg, neg_one_mul, integral_neg, zero_sub, sub_neg_eq_add] at hparts
    rw [firstModeSeparatedEntry, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    linarith only [hparts]
  exact hEq

theorem firstMode_integral_signedAuxJet_succ (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ici t, firstModeSignedAuxJet (j+1) s) = firstModeSignedAuxJet j t := by
  have hi : IntegrableOn (fun s => -firstModeSignedAuxJet (j+1) s) (Ioi t) := by
    change IntegrableOn (-firstModeSignedAuxJet (j+1)) (Ioi t)
    simpa only [pow_zero, one_mul] using
      ((firstMode_power_pair_integrable 0 (j+1) ht).mono_set Ioi_subset_Ici_self).neg
  have hz : Tendsto (firstModeSignedAuxJet j) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using firstMode_power_mul_auxJet_tendsto_zero 0 j ht
  have H := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s (_ : s ∈ Ici t) => firstModeSignedAuxJet_hasDerivAt j s) hi hz
  simpa only [integral_neg, zero_sub, neg_inj, integral_Ici_eq_integral_Ioi] using H

/-- The first deficit keeps the integral of the physical first summand. -/
theorem firstModeSeparatedEntry_deficit_one (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    firstModeSeparatedEntry k (k+1) t =
      2 * tailIntegral (W5.phiSummand 1) t := by
  induction k with
  | zero =>
    rw [firstModeSeparatedEntry_zero_succ 0 ht]
    have h₀ : IntegrableOn (firstModeSignedAuxJet 0) (Ici t) := by
      simpa only [pow_zero, one_mul] using firstMode_power_pair_integrable 0 0 ht
    have h₁ : IntegrableOn (firstModeSignedAuxJet 1) (Ici t) := by
      simpa only [pow_zero, one_mul] using firstMode_power_pair_integrable 0 1 ht
    unfold tailIntegral
    rw [← integral_const_mul]
    simp_rw [twice_phi_first_eq_auxJet_sub]
    rw [integral_sub h₁ h₀, firstMode_integral_signedAuxJet_succ 0 ht]
  | succ k ih =>
    rw [firstModeSeparatedEntry_succ_succ k (k+1) ht, ih]

/-- At the second deficit the corner entry is the undifferentiated physical
first summand. Dropping the lower-endpoint term would give the wrong entry. -/
theorem firstModeSeparatedEntry_deficit_two (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    firstModeSeparatedEntry k (k+2) t = 2 * W5.phiSummand 1 t := by
  induction k with
  | zero =>
    rw [firstModeSeparatedEntry_zero_succ 1 ht, firstMode_integral_signedAuxJet_succ 0 ht,
      twice_phi_first_eq_auxJet_sub]
  | succ k ih =>
    rw [firstModeSeparatedEntry_succ_succ k (k+2) ht, ih]

theorem firstModeSeparatedEntry_reduce {k j : ℕ} (hj : j ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    firstModeSeparatedEntry k j t = firstModeSeparatedEntry (k-j) 0 t := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    rw [firstModeSeparatedEntry_succ_succ l j ht, ih (by omega)]
    rw [show l+1-(j+1) = l-j by omega]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.firstModeSeparatedEntry_deficit_one
#print axioms Nuttall.LimitTwo.firstModeSeparatedEntry_deficit_two
#print axioms Nuttall.LimitTwo.firstModeSeparatedEntry_reduce
