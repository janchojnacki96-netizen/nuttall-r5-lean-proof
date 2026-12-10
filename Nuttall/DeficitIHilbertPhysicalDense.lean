module

public import Nuttall.DeficitIFourierL1L2
public import Nuttall.DeficitIHilbertFourierBound
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set ContinuousLinearMap
open scoped FourierTransform Convolution

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

theorem hilbertTruncatedKernel_measurable (ε R : ℝ) :
    Measurable (hilbertTruncatedKernel ε R) := by
  unfold hilbertTruncatedKernel
  exact Complex.continuous_ofReal.measurable.inv.indicator
    (measurableSet_Icc.union measurableSet_Icc)

theorem hilbertTruncatedKernel_norm_le {ε R : ℝ}
    (hε : 0 < ε) (x : ℝ) :
    ‖hilbertTruncatedKernel ε R x‖ ≤ ε⁻¹ := by
  rw [hilbertTruncatedKernel,
    ← hilbertTruncated_support_set hε]
  by_cases hx : x ∈ {y : ℝ | ε ≤ |y| ∧ |y| ≤ R}
  · rw [Set.indicator_of_mem hx, norm_inv,
      Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ hε hx.1
  · simp only [Set.indicator_of_notMem hx, norm_zero]
    exact inv_nonneg.mpr hε.le

/-- The physical integral exists at every evaluation point. -/
theorem boundedL1Kernel_row
    {k : ℝ → ℂ} {f : ℝ → E} {C : ℝ}
    (hkm : Measurable k)
    (hkb : ∀ x, ‖k x‖ ≤ C)
    (hf : Integrable f volume) (s : ℝ) :
    Integrable (fun t => k (s - t) • f t) volume ∧
      ‖∫ t : ℝ, k (s - t) • f t‖ ≤
        C * ∫ t : ℝ, ‖f t‖ := by
  have hm : Measurable (fun t : ℝ => k (s - t)) :=
    hkm.comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable
      (fun t => k (s - t) • f t) volume :=
    hm.aemeasurable.aestronglyMeasurable.fun_smul
      hf.aestronglyMeasurable
  have hmajor : ∀ᵐ t ∂(volume : Measure ℝ),
      ‖k (s - t) • f t‖ ≤ C * ‖f t‖ := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      (hkb (s - t)) (norm_nonneg _)
  have hdom := hf.norm.const_mul C
  refine ⟨hdom.mono' hmeas hmajor, ?_⟩
  calc
    _ ≤ ∫ t : ℝ, C * ‖f t‖ :=
      norm_integral_le_of_norm_le hdom hmajor
    _ = _ := integral_const_mul C _

/-- L¹ and L² membership, the actual Fourier identity,
and the L² bound on the core. -/
theorem boundedL1Kernel_convolution_core
    {k : ℝ → ℂ} {f : ℝ → E} {C M : ℝ}
    (hk : Integrable k volume)
    (hkm : Measurable k)
    (hkb : ∀ x, ‖k x‖ ≤ C)
    (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume)
    (hM : ∀ ξ, ‖𝓕 k ξ‖ ≤ M) :
    let g : ℝ → E := k ⋆[lsmul ℂ ℂ] f
    Integrable g volume ∧
      ∃ hg2 : MemLp g 2 volume,
        (∀ᵐ ξ ∂(volume : Measure ℝ),
          (𝓕 (hg2.toLp g)) ξ =
            (𝓕 k ξ) • (𝓕 (hf2.toLp f)) ξ) ∧
        ‖hg2.toLp g‖ ≤ M * ‖hf2.toLp f‖ := by
  dsimp only
  let g : ℝ → E := k ⋆[lsmul ℂ ℂ] f
  have hg1 : Integrable g volume :=
    hk.integrable_convolution (lsmul ℂ ℂ) hf1
  have hpoint (s : ℝ) :
      ‖g s‖ ≤ C * ∫ t : ℝ, ‖f t‖ := by
    change ‖(k ⋆[lsmul ℂ ℂ] f) s‖ ≤ _
    rw [convolution_lsmul_swap]
    exact (boundedL1Kernel_row hkm hkb hf1 s).2
  have hg2 : MemLp g 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      hg1.aestronglyMeasurable).2
    refine (hg1.norm.const_mul
      (C * ∫ t : ℝ, ‖f t‖)).mono' ?_ ?_
    · exact hg1.aestronglyMeasurable.norm.pow 2
    · refine Filter.Eventually.of_forall (fun s => ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_right
        (hpoint s) (norm_nonneg _)
  have heq : ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (hg2.toLp g)) ξ =
        (𝓕 k ξ) • (𝓕 (hf2.toLp f)) ξ := by
    filter_upwards [fourier_L1_L2_ae_eq hf1 hf2,
      fourier_L1_L2_ae_eq hg1 hg2] with ξ hin hout
    rw [hout, hin]
    exact Real.fourier_smul_convolution_eq hk hf1 ξ
  have hnorm :
      ‖𝓕 (hg2.toLp g)‖ ≤
        M * ‖𝓕 (hf2.toLp f)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [heq] with ξ hξ
    rw [hξ, norm_smul]
    exact mul_le_mul_of_nonneg_right
      (hM ξ) (norm_nonneg _)
  exact ⟨hg1, hg2, heq,
    by simpa only [Lp.norm_fourier_eq] using hnorm⟩

/-- The raw Hilbert kernel corresponds to a=1;
a can also absorb orientation and normalization. -/
theorem hilbertPhysicalConvolution_dense_l2_bound
    {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R)
    (a : ℂ) {f : ℝ → E}
    (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    let k : ℝ → ℂ :=
      fun x => a * hilbertTruncatedKernel ε R x
    let g : ℝ → E := k ⋆[lsmul ℂ ℂ] f
    Integrable g volume ∧
      ∃ hg2 : MemLp g 2 volume,
        (∀ᵐ ξ ∂(volume : Measure ℝ),
          (𝓕 (hg2.toLp g)) ξ =
            (𝓕 k ξ) • (𝓕 (hf2.toLp f)) ξ) ∧
        ‖hg2.toLp g‖ ≤
          (6 * ‖a‖) * ‖hf2.toLp f‖ := by
  dsimp only
  let k : ℝ → ℂ :=
    fun x => a * hilbertTruncatedKernel ε R x
  have hk : Integrable k volume :=
    (hilbertTruncatedKernel_integrable hε hεR).const_mul a
  have hm : Measurable k :=
    measurable_const.mul
      (hilbertTruncatedKernel_measurable ε R)
  have hb (x : ℝ) : ‖k x‖ ≤ ‖a‖ * ε⁻¹ := by
    dsimp [k]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hilbertTruncatedKernel_norm_le hε x)
      (norm_nonneg a)
  have hM (ξ : ℝ) : ‖𝓕 k ξ‖ ≤ 6 * ‖a‖ := by
    change ‖𝓕 (fun x =>
      a * hilbertTruncatedKernel ε R x) ξ‖ ≤ _
    rw [hilbertTruncated_fourier_oriented hε hεR ξ a,
      ← hilbertTruncated_fourier_eq hε hεR ξ,
      norm_mul]
    calc
      _ ≤ ‖a‖ * 6 := mul_le_mul_of_nonneg_left
        (hilbertTruncated_fourier_norm_le hε hεR ξ)
        (norm_nonneg a)
      _ = _ := mul_comm _ _
  exact boundedL1Kernel_convolution_core
    hk hm hb hf1 hf2 hM

/-- Physical Cauchy normalization: x=s-t,
so 1/(t-s) has a minus sign. -/
theorem hilbertCauchyConvolution_dense_l2_bound
    {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R)
    (σ : ℂ) (hσ : ‖σ‖ = 1)
    {f : ℝ → E}
    (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    let k : ℝ → ℂ := fun x =>
      (-σ / (2 * (Real.pi : ℂ) * Complex.I)) *
        hilbertTruncatedKernel ε R x
    let g : ℝ → E := k ⋆[lsmul ℂ ℂ] f
    Integrable g volume ∧
      ∃ hg2 : MemLp g 2 volume,
        (∀ᵐ ξ ∂(volume : Measure ℝ),
          (𝓕 (hg2.toLp g)) ξ =
            ((σ / (Real.pi : ℂ)) *
              (↑(∫ x in ε..R,
                Real.sin (2 * Real.pi * ξ * x) / x) : ℂ)) •
              (𝓕 (hf2.toLp f)) ξ) ∧
        ‖hg2.toLp g‖ ≤
          (3 / Real.pi) * ‖hf2.toLp f‖ := by
  dsimp only
  let a : ℂ := -σ / (2 * (Real.pi : ℂ) * Complex.I)
  obtain ⟨hg1, hg2, heq, hb⟩ :=
    hilbertPhysicalConvolution_dense_l2_bound
      hε hεR a hf1 hf2
  have hs : 6 * ‖a‖ = 3 / Real.pi := by
    dsimp [a]
    simp only [norm_div, norm_neg, hσ, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero] <;> ring
  refine ⟨hg1, hg2, ?_, by simpa only [hs] using hb⟩
  filter_upwards [heq] with ξ hξ
  rw [hξ]
  change (𝓕 (fun x =>
    (-σ / (2 * (Real.pi : ℂ) * Complex.I)) *
      hilbertTruncatedKernel ε R x) ξ) •
        (𝓕 (hf2.toLp f)) ξ = _
  rw [hilbertTruncated_cauchy_fourier_eq hε hεR ξ σ]

end Nuttall.DeficitI
