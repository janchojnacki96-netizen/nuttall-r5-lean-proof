module

public import Nuttall.DeficitIL2Dominated
public import Nuttall.DeficitIHilbertPhysicalAll
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal FourierTransform Topology

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Use the actual functions in the DCT; choose representatives only
separately for each multiplier, not on an uncountable common null set. -/
theorem l2FourierMultiplier_strong_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ι → ℝ → ℂ} {mInf : ℝ → ℂ}
    (hm : ∀ i, MemLp (m i) ⊤ volume)
    (hmInf : MemLp mInf ⊤ volume)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᶠ i in l, ∀ ξ, ‖m i ξ‖ ≤ M)
    (hboundInf : ∀ ξ, ‖mInf ξ‖ ≤ M)
    (hlim : ∀ ξ, Tendsto (fun i => m i ξ) l (𝓝 (mInf ξ)))
    (F : Lp E 2 (volume : Measure ℝ)) :
    Tendsto (fun i => l2FourierMultiplier (hm i) F) l
      (𝓝 (l2FourierMultiplier hmInf F)) := by
  let G : Lp E 2 (volume : Measure ℝ) := 𝓕 F
  let u : ι → ℝ → E := fun i x => (m i x - mInf x) • G x
  let b : ℝ → E := fun x => ((↑(2 * M) : ℂ)) • G x
  have hb : MemLp b 2 volume :=
    (Lp.memLp G).const_smul (↑(2 * M) : ℂ)
  have hu (i : ι) : AEStronglyMeasurable (u i) volume :=
    ((hm i).aestronglyMeasurable.sub hmInf.aestronglyMeasurable).fun_smul
      (Lp.aestronglyMeasurable G)
  have hdom : ∀ᶠ i in l, ∀ᵐ x ∂(volume : Measure ℝ),
      ‖u i x‖ ≤ ‖b x‖ := by
    filter_upwards [hbound] with i hi
    refine ae_of_all _ (fun x => ?_)
    dsimp [u, b]
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) hM)]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans
        (by linarith only [hi x, hboundInf x]))
      (norm_nonneg _)
  have hpoint : ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun i => u i x) l (𝓝 (0 : E)) := by
    refine ae_of_all _ (fun x => ?_)
    have hx : Tendsto (fun i => m i x - mInf x) l
        (𝓝 (0 : ℂ)) := by
      simpa only [sub_self] using (hlim x).sub
        (tendsto_const_nhds :
          Tendsto (fun _ : ι => mInf x) l (𝓝 (mInf x)))
    simpa only [u, zero_smul] using hx.smul
      (tendsto_const_nhds :
        Tendsto (fun _ : ι => G x) l (𝓝 (G x)))
  have hDCT :=
    tendsto_eLpNorm_two_zero_of_dominated hu hb hdom hpoint
  let H (i : ι) : Lp E 2 (volume : Measure ℝ) :=
    𝓕 (l2FourierMultiplier (hm i) F)
  let HInf : Lp E 2 (volume : Measure ℝ) :=
    𝓕 (l2FourierMultiplier hmInf F)
  have hd (i : ι) : eLpNorm ((⇑(H i) : ℝ → E) - (⇑HInf : ℝ → E)) 2 volume =
        eLpNorm (u i) 2 volume := by
    apply eLpNorm_congr_ae
    filter_upwards [l2FourierMultiplier_ae (hm i) F,
      l2FourierMultiplier_ae hmInf F] with x hx hy
    change (𝓕 (l2FourierMultiplier (hm i) F) : Lp E 2 volume) x -
      (𝓕 (l2FourierMultiplier hmInf F) : Lp E 2 volume) x = u i x
    rw [hx, hy]
    exact (sub_smul _ _ _).symm
  have hF : Tendsto H l (𝓝 HInf) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    exact Filter.Tendsto.congr (fun i => (hd i).symm) hDCT
  have hback :=
    (fourierInvCLM ℂ (Lp E 2 (volume : Measure ℝ))).continuous.tendsto
      (𝓕 (l2FourierMultiplier hmInf F))
  simpa only [H, HInf, Function.comp_def, fourierInvCLM_apply,
    fourierInv_fourier_eq] using hback.comp hF

abbrev hilbertJointCutoffFilter : Filter (ℝ × ℝ) :=
  (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ)

theorem hilbertJointCutoffFilter_countablyGenerated :
    hilbertJointCutoffFilter.IsCountablyGenerated := by
  infer_instance

theorem hilbertJointCutoffFilter_eventually_valid :
    ∀ᶠ p in hilbertJointCutoffFilter,
      0 < p.1 ∧ p.1 ≤ p.2 := by
  have he0 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e :=
    self_mem_nhdsWithin
  have he1 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [
    (he0.and he1).prod_mk (eventually_ge_atTop (1 : ℝ))]
    with p hp
  exact ⟨hp.1.1, hp.1.2.le.trans hp.2⟩

/-- Outside the eventual valid set use the zero multiplier. -/
@[expose] def hilbertCutoffMultiplier (a : ℂ) (p : ℝ × ℝ) : ℝ → ℂ :=
  if 0 < p.1 ∧ p.1 ≤ p.2 then
    fun ξ => a * 𝓕 (hilbertTruncatedKernel p.1 p.2) ξ
  else 0

theorem hilbertCutoffMultiplier_memLp_top
    (a : ℂ) (p : ℝ × ℝ) :
    MemLp (hilbertCutoffMultiplier a p) ⊤ volume := by
  by_cases hp : 0 < p.1 ∧ p.1 ≤ p.2
  · rw [hilbertCutoffMultiplier, if_pos hp]
    exact (l1Fourier_memLp_top
      (hilbertTruncatedKernel_integrable hp.1 hp.2)
      (hilbertTruncated_fourier_norm_le hp.1 hp.2)).const_mul a
  · rw [hilbertCutoffMultiplier, if_neg hp]
    simp

theorem hilbertCutoffMultiplier_norm_le
    (a : ℂ) (p : ℝ × ℝ) (ξ : ℝ) :
    ‖hilbertCutoffMultiplier a p ξ‖ ≤ 6 * ‖a‖ := by
  by_cases hp : 0 < p.1 ∧ p.1 ≤ p.2
  · rw [hilbertCutoffMultiplier, if_pos hp, norm_mul]
    calc
      _ ≤ ‖a‖ * 6 := mul_le_mul_of_nonneg_left
        (hilbertTruncated_fourier_norm_le hp.1 hp.2 ξ)
        (norm_nonneg a)
      _ = _ := mul_comm _ _
  · simp [hilbertCutoffMultiplier, hp,
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (norm_nonneg a)]

@[expose] def hilbertLimitMultiplier (a : ℂ) (D : ℝ) : ℝ → ℂ :=
  fun ξ => a * (-(2 * Complex.I) * (↑(Real.sign ξ * D) : ℂ))

theorem hilbertLimitMultiplier_norm_le
    (a : ℂ) {D : ℝ} (hD : |D| ≤ 3) (ξ : ℝ) :
    ‖hilbertLimitMultiplier a D ξ‖ ≤ 6 * ‖a‖ := by
  have hs : |Real.sign ξ * D| ≤ 3 := by
    rcases Real.sign_apply_eq ξ with hn | hz | hp
    · simpa only [hn, neg_one_mul, abs_neg] using hD
    · simp [hz]
    · simpa only [hp, one_mul] using hD
  simp only [hilbertLimitMultiplier, norm_mul, norm_neg,
    Complex.norm_two, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  rw [← abs_mul]
  calc
    _ ≤ ‖a‖ * (2 * 3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by norm_num))
      (norm_nonneg a)
    _ = _ := by ring

theorem hilbertLimitMultiplier_memLp_top
    (a : ℂ) {D : ℝ} (hD : |D| ≤ 3) :
    MemLp (hilbertLimitMultiplier a D) ⊤ volume := by
  have hsign : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite
      (measurableSet_lt measurable_id measurable_const)
      measurable_const
      (Measurable.ite
        (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  have hm : Measurable (hilbertLimitMultiplier a D) :=
    measurable_const.mul
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (hsign.mul measurable_const)))
  exact memLp_top_of_bound
    hm.aemeasurable.aestronglyMeasurable (6 * ‖a‖)
    (ae_of_all _ (hilbertLimitMultiplier_norm_le a hD))

/-- A common scalar constant for all frequencies and all normalization factors.
Strong convergence along the genuine joint cutoff filter. -/
theorem diagonalHilbert_truncated_strongLimit :
    ∃ D : ℝ, |D| ≤ 3 ∧ ∀ a : ℂ,
      ∃ hmInf : MemLp (hilbertLimitMultiplier a D) ⊤ volume,
        (∀ F : Lp E 2 (volume : Measure ℝ),
          Tendsto
            (fun p =>
              l2FourierMultiplier
                (hilbertCutoffMultiplier_memLp_top a p) F)
            hilbertJointCutoffFilter
            (𝓝 (l2FourierMultiplier hmInf F))) ∧
        (∀ F : Lp E 2 (volume : Measure ℝ),
          ‖l2FourierMultiplier hmInf F‖ ≤
            (6 * ‖a‖) * ‖F‖) := by
  obtain ⟨D, hD, _, hfreq⟩ := hilbertSine_frequency_limit
  refine ⟨D, hD, fun a => ?_⟩
  let hmInf := hilbertLimitMultiplier_memLp_top a hD
  refine ⟨hmInf, ?_, fun F =>
    l2FourierMultiplier_norm_le hmInf
      (hilbertLimitMultiplier_norm_le a hD) F⟩
  intro F
  letI : hilbertJointCutoffFilter.IsCountablyGenerated :=
    hilbertJointCutoffFilter_countablyGenerated
  refine l2FourierMultiplier_strong_tendsto
    (hilbertCutoffMultiplier_memLp_top a) hmInf
    (M := 6 * ‖a‖) (by positivity)
    (Eventually.of_forall (hilbertCutoffMultiplier_norm_le a))
    (hilbertLimitMultiplier_norm_le a hD) ?_ F
  intro ξ
  have h := hfreq (2 * Real.pi * ξ)
  rw [(hilbertSine_fourier_scale ξ).1] at h
  have hc :=
    (Complex.continuous_ofReal.tendsto (Real.sign ξ * D)).comp h
  have hh := (hc.const_mul (-(2 * Complex.I))).const_mul a
  refine Filter.Tendsto.congr' ?_ hh
  filter_upwards [hilbertJointCutoffFilter_eventually_valid]
    with p hp
  simp only [hilbertCutoffMultiplier, if_pos hp,
    hilbertTruncated_fourier_eq hp.1 hp.2 ξ, Function.comp_def]

end Nuttall.DeficitI
