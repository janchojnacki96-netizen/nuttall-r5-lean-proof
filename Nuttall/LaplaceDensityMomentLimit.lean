import Nuttall.LaplaceDensityDerivatives
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

namespace Nuttall

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def dampedDensityMoment (f : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), t^n*Real.exp (-s*t)*f t

theorem integrable_dampedDensityMoment {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume) (n : ℕ) {s : ℝ} (hs : 0<s) :
    IntegrableOn (fun t => t^n*Real.exp (-s*t)*f t) (Ioi (0:ℝ)) volume := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have H : Integrable (fun t => ((n.factorial:ℝ)/s^n)*‖f t‖) μ := hi.norm.const_mul _
  refine H.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  simp only [norm_mul,Real.norm_eq_abs,abs_pow,abs_of_nonneg (Set.mem_Ioi.mp ht).le,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (pow_mul_neg_exp_le_factorial hs le_rfl (Set.mem_Ioi.mp ht).le n) (abs_nonneg _)

theorem dampedDensityMoment_eq_signed_deriv {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume) (n : ℕ) {s : ℝ} (hs : 0<s) :
    dampedDensityMoment f n s =
      (-1:ℝ)^n * iteratedDeriv n (weightedLaplaceDensity f 0) s := by
  rw [iteratedDeriv_laplaceDensity hf hi n hs,weightedLaplaceDensity,dampedDensityMoment,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [show -t=(-1:ℝ)*t by ring,mul_pow]
  have h : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((-1:ℝ)^n * (-1:ℝ)^n) * (t^n*Real.exp (-s*t)*f t) := by
      rw [h,one_mul]
    _ = _ := by ring

/-- Monotone convergence at zero. A finite right derivative limit gives
the unweighted moment, without assuming its finiteness in advance. -/
theorem densityMoment_eq_of_laplace_deriv_limit {f : ℝ → ℝ}
    (hf : Measurable f) (hnn : ∀ t, 0≤f t)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume) (n : ℕ) {L : ℝ}
    (hL : Tendsto (fun s => (-1:ℝ)^n*iteratedDeriv n (weightedLaplaceDensity f 0) s)
      (𝓝[Set.Ioi 0] 0) (𝓝 L)) :
    IntegrableOn (fun t => t^n*f t) (Ioi (0:ℝ)) volume ∧
      (∫ t in Ioi (0:ℝ),t^n*f t)=L := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let s (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
  have hs₀ (k : ℕ) : 0<s k := by dsimp [s]; positivity
  have hs : Tendsto s atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (_:ℝ) tendsto_natCast_atTop_atTop)
  have hsR : Tendsto s atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall hs₀⟩
  have hm : Tendsto (fun k => dampedDensityMoment f n (s k)) atTop (𝓝 L) :=
    (hL.comp hsR).congr fun k => (dampedDensityMoment_eq_signed_deriv hf hi n (hs₀ k)).symm
  let F (k : ℕ) (t : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (if 0≤t then t^n*Real.exp (-(s k)*t)*f t else 0)
  have hMon : Monotone F := by
    intro i j hij t
    by_cases ht : 0≤t
    · simp only [F,if_pos ht]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (hnn t)
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
      apply Real.exp_le_exp.mpr
      have hh : s j ≤ s i := by
        dsimp only [s]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hh) ht
    · simp [F,ht]
  have hF (k : ℕ) : Measurable (F k) := by
    unfold F
    exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const).ennreal_ofReal
  have hF_lim : ∀ᵐ t ∂μ, (⨆ k,F k t) = ENNReal.ofReal (t^n*f t) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have hp : Tendsto (fun k => F k t) atTop (𝓝 (ENNReal.ofReal (t^n*f t))) := by
      simp only [F,if_pos (Set.mem_Ioi.mp ht).le]
      have h := (Real.continuous_exp.continuousAt.tendsto.comp ((hs.neg).mul_const t))
      simpa using ENNReal.tendsto_ofReal
        (((tendsto_const_nhds (x:=t^n)).mul h).mul_const (f t))
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun i j hij => hMon hij t)) hp
  have hIl (k : ℕ) :
      ∫⁻ t,F k t ∂μ = ENNReal.ofReal (dampedDensityMoment f n (s k)) := by
    rw [dampedDensityMoment,ofReal_integral_eq_lintegral_ofReal
      (integrable_dampedDensityMoment hf hi n (hs₀ k))]
    · exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht => by simp [F,(Set.mem_Ioi.mp ht).le])
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le) (hnn t)
  have hMonI : Monotone (fun k => ∫⁻ t,F k t ∂μ) :=
    fun i j hij => lintegral_mono (hMon hij)
  have hEq : ∫⁻ t, ENNReal.ofReal (t^n*f t) ∂μ = ENNReal.ofReal L := by
    rw [← lintegral_congr_ae hF_lim,lintegral_iSup hF hMon]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hMonI)
      ((ENNReal.tendsto_ofReal hm).congr fun k => (hIl k).symm)
  have hPos : 0 ≤ᵐ[μ] (fun t => t^n*f t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le _) (hnn t)
  have hInt : Integrable (fun t => t^n*f t) μ :=
    ⟨(by fun_prop : Measurable (fun t : ℝ => t^n*f t)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hPos).mpr (by rw [hEq]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  have hL₀ : 0≤L := ge_of_tendsto' hm fun k =>
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      mul_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp ht).le _) (Real.exp_pos _).le) (hnn t))
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hPos) hL₀).mp
    ((ofReal_integral_eq_lintegral_ofReal hInt hPos).trans hEq)

#print axioms densityMoment_eq_of_laplace_deriv_limit

end Nuttall
