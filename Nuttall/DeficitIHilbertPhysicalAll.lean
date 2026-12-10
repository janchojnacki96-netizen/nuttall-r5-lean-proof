module

public import Nuttall.DeficitIHilbertL2Rows
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory ContinuousLinearMap FourierTransform Filter Set
open scoped ENNReal Convolution FourierTransform SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The ordinary Fourier transform of an L¹ kernel
with a bounded multiplier is L∞. -/
theorem l1Fourier_memLp_top {k : ℝ → ℂ} {M : ℝ}
    (hk : Integrable k volume)
    (hM : ∀ ξ, ‖𝓕 k ξ‖ ≤ M) :
    MemLp (𝓕 k) ⊤ volume := by
  have hL : Continuous
      (fun p : ℝ × ℝ => innerₗ ℝ p.1 p.2) := by
    simpa only [innerₗ_apply_apply] using
      (continuous_inner : Continuous
        (fun p : ℝ × ℝ => inner ℝ p.1 p.2))
  have hc : Continuous (𝓕 k) :=
    VectorFourier.fourierIntegral_continuous
      (L := innerₗ ℝ) Real.continuous_fourierChar hL hk
  exact memLp_top_of_bound hc.aestronglyMeasurable M
    (Eventually.of_forall hM)

/-- F₂⁻¹ M_m F₂, using Mathlib's L∞ × L² → L²
continuous bilinear map. -/
def l2FourierMultiplier {m : ℝ → ℂ}
    (hm : MemLp m ⊤ volume) :
    Lp E 2 (volume : Measure ℝ) →L[ℂ]
      Lp E 2 (volume : Measure ℝ) :=
  (fourierInvCLM ℂ (Lp E 2 (volume : Measure ℝ))) ∘L
    ((lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).holderL
      volume ⊤ 2 2 (hm.toLp m)) ∘L
    (fourierCLM ℂ (Lp E 2 (volume : Measure ℝ)))

theorem l2FourierMultiplier_ae {m : ℝ → ℂ}
    (hm : MemLp m ⊤ volume)
    (F : Lp E 2 (volume : Measure ℝ)) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (l2FourierMultiplier hm F)) ξ =
        m ξ • (𝓕 F) ξ := by
  let B : ℂ →L[ℂ] E →L[ℂ] E := lsmul ℂ ℂ
  have heq : 𝓕 (l2FourierMultiplier hm F) =
      B.holder 2 (hm.toLp m) (𝓕 F) := by
    change 𝓕 (𝓕⁻
      (B.holder 2 (hm.toLp m) (𝓕 F))) = _
    exact fourier_fourierInv_eq _
  rw [heq]
  filter_upwards [
    B.coeFn_holder (r := 2) (hm.toLp m) (𝓕 F),
    hm.coeFn_toLp] with ξ h₁ h₂
  simpa only [B, lsmul_apply, h₂] using h₁

theorem l2FourierMultiplier_norm_le {m : ℝ → ℂ}
    (hm : MemLp m ⊤ volume)
    {M : ℝ} (hM : ∀ ξ, ‖m ξ‖ ≤ M)
    (F : Lp E 2 (volume : Measure ℝ)) :
    ‖l2FourierMultiplier hm F‖ ≤ M * ‖F‖ := by
  have h : ‖𝓕 (l2FourierMultiplier hm F)‖ ≤
      M * ‖𝓕 F‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [l2FourierMultiplier_ae hm F]
      with ξ hξ
    rw [hξ, norm_smul]
    exact mul_le_mul_of_nonneg_right
      (hM ξ) (norm_nonneg _)
  simpa only [Lp.norm_fourier_eq] using h

/-- First identify the continuous spectral operator
on the L¹ ∩ L² core. -/
theorem boundedL2Kernel_convolution_core_eq
    {k : ℝ → ℂ} {C M : ℝ}
    (hk : Integrable k volume)
    (hkm : Measurable k)
    (hkb : ∀ x, ‖k x‖ ≤ C)
    (hM : ∀ ξ, ‖𝓕 k ξ‖ ≤ M)
    (F : Lp E 2 (volume : Measure ℝ))
    (hF : Integrable (F : ℝ → E) volume) :
    (⇑(l2FourierMultiplier
      (l1Fourier_memLp_top hk hM) F)) =ᵐ[volume]
        k ⋆[lsmul ℂ ℂ] (F : ℝ → E) := by
  let g : ℝ → E :=
    k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
  obtain ⟨hg1, hg2, heq, hb⟩ :=
    boundedL1Kernel_convolution_core
      hk hkm hkb hF (Lp.memLp F) hM
  have heq' : ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (hg2.toLp g)) ξ =
        (𝓕 k ξ) • (𝓕 F) ξ := by
    simpa only [Lp.toLp_coeFn, g] using heq
  have hA :
      l2FourierMultiplier
        (l1Fourier_memLp_top hk hM) F =
          hg2.toLp g := by
    apply (Lp.fourierTransformₗᵢ ℝ E).injective
    change
      𝓕 (l2FourierMultiplier
        (l1Fourier_memLp_top hk hM) F) =
          𝓕 (hg2.toLp g)
    apply Lp.ext
    exact Filter.EventuallyEq.trans (l2FourierMultiplier_ae
      (l1Fourier_memLp_top hk hM) F) (Filter.EventuallyEq.symm heq')
  rw [hA]
  exact hg2.coeFn_toLp

/-- The same spectral operator equals the genuine
convolution on all L².
Only fixed-cutoff convergence is used here. -/
theorem boundedL2Kernel_convolution_all_eq
    {k : ℝ → ℂ} {C M : ℝ}
    (hk : Integrable k volume)
    (hk2 : MemLp k 2 volume)
    (hkm : Measurable k)
    (hkb : ∀ x, ‖k x‖ ≤ C)
    (hM : ∀ ξ, ‖𝓕 k ξ‖ ≤ M)
    (F : Lp E 2 (volume : Measure ℝ)) :
    (⇑(l2FourierMultiplier
      (l1Fourier_memLp_top hk hM) F)) =ᵐ[volume]
        k ⋆[lsmul ℂ ℂ] (F : ℝ → E) := by
  let A : Lp E 2 (volume : Measure ℝ) →L[ℂ]
      Lp E 2 (volume : Measure ℝ) :=
    l2FourierMultiplier (l1Fourier_memLp_top hk hM)

  -- Density only in L² is required.
  have hd : DenseRange
      (SchwartzMap.toLpCLM ℝ E 2
        (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM
      (p := 2) ENNReal.ofNat_ne_top

  obtain ⟨u, hu, hlim⟩ :=
    mem_closure_iff_seq_limit.mp (hd F)

  -- Every approximating Schwartz function is also L¹.
  have hcore (n : ℕ) :
      Integrable (u n : ℝ → E) volume := by
    obtain ⟨φ, hφ⟩ := hu n
    rw [← hφ]
    change Integrable
      (⇑(φ.toLp 2 volume)) volume
    exact φ.integrable.congr
      (φ.coeFn_toLp 2 volume).symm

  -- Agreement on the dense core.
  have heq (n : ℕ) :
      (⇑(A (u n))) =ᵐ[volume]
        k ⋆[lsmul ℂ ℂ] (u n : ℝ → E) :=
    boundedL2Kernel_convolution_core_eq
      hk hkm hkb hM (u n) (hcore n)

  -- Spectral convergence in L².
  have hA : Tendsto (fun n => A (u n))
      atTop (𝓝 (A F)) :=
    (A.continuous.tendsto F).comp hlim

  -- Extract one subsequence converging almost everywhere.
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae

  -- One common full-measure set for all approximants.
  have hall : ∀ᵐ s ∂(volume : Measure ℝ),
      ∀ n : ℕ,
        (A (u n)) s =
          (k ⋆[lsmul ℂ ℂ] (u n : ℝ → E)) s :=
    ae_all_iff.2 heq

  change (⇑(A F)) =ᵐ[volume]
    k ⋆[lsmul ℂ ℂ] (F : ℝ → E)

  filter_upwards [hall, hae]
    with s hs hlimAE

  -- Pointwise physical convergence follows from the
  -- already verified fixed-kernel Lipschitz estimate.
  have hphys : Tendsto
      (fun n =>
        (k ⋆[lsmul ℂ ℂ] (u n : ℝ → E)) s)
      atTop
      (𝓝 ((k ⋆[lsmul ℂ ℂ] (F : ℝ → E)) s)) :=
    ((l2Kernel_convolution_eval_lipschitz
      (E := E) hk2 s).continuous.tendsto F).comp hlim

  have hphysSub : Tendsto
      (fun n => (A (u (ns n))) s)
      atTop
      (𝓝 ((k ⋆[lsmul ℂ ℂ] (F : ℝ → E)) s)) :=
    Filter.Tendsto.congr
      (fun n => (hs (ns n)).symm)
      (hphys.comp hns.tendsto_atTop)

  exact tendsto_nhds_unique hlimAE hphysSub

/-- The identification also holds for any chosen
function representative. -/
theorem boundedL2Kernel_convolution_all_eq_rep
    {k : ℝ → ℂ} {C M : ℝ}
    (hk : Integrable k volume)
    (hk2 : MemLp k 2 volume)
    (hkm : Measurable k)
    (hkb : ∀ x, ‖k x‖ ≤ C)
    (hM : ∀ ξ, ‖𝓕 k ξ‖ ≤ M)
    {f : ℝ → E} (hf : MemLp f 2 volume) :
    (⇑(l2FourierMultiplier
      (l1Fourier_memLp_top hk hM)
      (hf.toLp f))) =ᵐ[volume]
        k ⋆[lsmul ℂ ℂ] f := by
  have hc :
      k ⋆[lsmul ℂ ℂ] (⇑(hf.toLp f)) =
        k ⋆[lsmul ℂ ℂ] f :=
    l2Kernel_convolution_congr
      Filter.EventuallyEq.rfl hf.coeFn_toLp
  rw [← hc]
  exact boundedL2Kernel_convolution_all_eq
    hk hk2 hkm hkb hM (hf.toLp f)

/-- The raw or scaled finite-cutoff kernel:
genuine L² convolution, Fourier identity and uniform
norm, now for every L² input. -/
theorem diagonalHilbert_truncated_physical_eq_spectral
    {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R)
    (a : ℂ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    let k : ℝ → ℂ :=
      fun x => a * hilbertTruncatedKernel ε R x
    let g : ℝ → E :=
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
    (∀ s : ℝ,
      Integrable (fun t => k (s - t) • F t) volume) ∧
      ∃ hg : MemLp g 2 volume,
        (∀ᵐ ξ ∂(volume : Measure ℝ),
          (𝓕 (hg.toLp g)) ξ =
            (𝓕 k ξ) • (𝓕 F) ξ) ∧
        ‖hg.toLp g‖ ≤ (6 * ‖a‖) * ‖F‖ := by
  dsimp only
  let k : ℝ → ℂ :=
    fun x => a * hilbertTruncatedKernel ε R x
  let g : ℝ → E :=
    k ⋆[lsmul ℂ ℂ] (F : ℝ → E)

  have hk : Integrable k volume :=
    (hilbertTruncatedKernel_integrable
      hε hεR).const_mul a

  have hk2 : MemLp k 2 volume :=
    (hilbertTruncatedKernel_memLp_two
      hε hεR).const_mul a

  have hkm : Measurable k :=
    measurable_const.mul
      (hilbertTruncatedKernel_measurable ε R)

  have hkb (x : ℝ) :
      ‖k x‖ ≤ ‖a‖ * ε⁻¹ := by
    dsimp [k]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hilbertTruncatedKernel_norm_le hε x)
      (norm_nonneg a)

  have hM (ξ : ℝ) :
      ‖𝓕 k ξ‖ ≤ 6 * ‖a‖ := by
    change ‖𝓕 (fun x =>
      a * hilbertTruncatedKernel ε R x) ξ‖ ≤ _
    rw [hilbertTruncated_fourier_oriented
      hε hεR ξ a,
      ← hilbertTruncated_fourier_eq hε hεR ξ,
      norm_mul]
    calc
      _ ≤ ‖a‖ * 6 :=
        mul_le_mul_of_nonneg_left
          (hilbertTruncated_fourier_norm_le
            hε hεR ξ)
          (norm_nonneg a)
      _ = _ := mul_comm _ _

  let A : Lp E 2 (volume : Measure ℝ) :=
    l2FourierMultiplier
      (l1Fourier_memLp_top hk hM) F

  have ha : (⇑A) =ᵐ[volume] g :=
    boundedL2Kernel_convolution_all_eq
      hk hk2 hkm hkb hM F

  have hg : MemLp g 2 volume :=
    (memLp_congr_ae ha).mp (Lp.memLp A)

  have hAg : A = hg.toLp g :=
    Lp.ext (ha.trans hg.coeFn_toLp.symm)

  refine ⟨fun s =>
    l2Kernel_row_integrable hk2 (Lp.memLp F) s,
    hg, ?_, ?_⟩
  · rw [← hAg]
    exact l2FourierMultiplier_ae
      (l1Fourier_memLp_top hk hM) F
  · rw [← hAg]
    exact l2FourierMultiplier_norm_le
      (l1Fourier_memLp_top hk hM) hM F

/-- Physical sign and Cauchy normalization
for every L² input. -/
theorem diagonalCauchy_truncated_all_l2_bound
    {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R)
    (σ : ℂ) (hσ : ‖σ‖ = 1)
    (F : Lp E 2 (volume : Measure ℝ)) :
    let k : ℝ → ℂ := fun x =>
      (-σ / (2 * (Real.pi : ℂ) * Complex.I)) *
        hilbertTruncatedKernel ε R x
    let g : ℝ → E :=
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
    (∀ s : ℝ,
      Integrable (fun t => k (s - t) • F t) volume) ∧
      ∃ hg : MemLp g 2 volume,
        (∀ᵐ ξ ∂(volume : Measure ℝ),
          (𝓕 (hg.toLp g)) ξ =
            ((σ / (Real.pi : ℂ)) *
              (↑(∫ x in ε..R,
                Real.sin (2 * Real.pi * ξ * x) / x) : ℂ)) •
                  (𝓕 F) ξ) ∧
        ‖hg.toLp g‖ ≤ (3 / Real.pi) * ‖F‖ := by
  dsimp only
  let a : ℂ :=
    -σ / (2 * (Real.pi : ℂ) * Complex.I)

  obtain ⟨hrow, hg, heq, hb⟩ :=
    diagonalHilbert_truncated_physical_eq_spectral
      hε hεR a F

  have hs : 6 * ‖a‖ = 3 / Real.pi := by
    dsimp [a]
    simp only [norm_div, norm_neg, hσ, norm_mul,
      Complex.norm_two, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero] <;> ring

  refine ⟨hrow, hg, ?_,
    by simpa only [hs] using hb⟩

  filter_upwards [heq] with ξ hξ
  rw [hξ]
  change
    (𝓕 (fun x =>
      (-σ / (2 * (Real.pi : ℂ) * Complex.I)) *
        hilbertTruncatedKernel ε R x) ξ) •
          (𝓕 F) ξ = _
  rw [hilbertTruncated_cauchy_fourier_eq
    hε hεR ξ σ]

end Nuttall.DeficitI
