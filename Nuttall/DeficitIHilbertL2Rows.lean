module

public import Nuttall.DeficitIHilbertPhysicalDense
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.NormNum

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory ContinuousLinearMap
open scoped Convolution ENNReal

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

theorem hilbertTruncatedKernel_memLp_two {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) :
    MemLp (hilbertTruncatedKernel ε R) 2 volume := by
  have hk := hilbertTruncatedKernel_integrable hε hεR
  apply (memLp_two_iff_integrable_sq_norm
    hk.aestronglyMeasurable).2
  refine (hk.norm.const_mul ε⁻¹).mono'
    (hk.aestronglyMeasurable.norm.pow 2) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right
    (hilbertTruncatedKernel_norm_le hε x)
    (norm_nonneg _)

/-- Genuine integrability at every evaluation point. -/
theorem l2Kernel_row_integrable
    {k : ℝ → ℂ} {f : ℝ → E}
    (hk : MemLp k 2 volume)
    (hf : MemLp f 2 volume) (s : ℝ) :
    Integrable (fun t => k (s - t) • f t) volume := by
  have h : ConvolutionExists k f (lsmul ℂ ℂ) volume :=
    ConvolutionExists.of_memLp_memLp (lsmul ℂ ℂ) hk hf
  exact convolutionExistsAt_iff_integrable_swap.mp (h s)

/-- Pointwise Cauchy--Schwarz. -/
theorem l2Kernel_convolution_pointwise_bound
    {k : ℝ → ℂ} {f : ℝ → E}
    (hk : MemLp k 2 volume)
    (hf : MemLp f 2 volume) (s : ℝ) :
    ‖(k ⋆[lsmul ℂ ℂ] f) s‖ ≤
      (eLpNorm k 2 volume).toReal *
        (eLpNorm f 2 volume).toReal := by
  have h := enorm_convolution_le
    (lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E)
    (p := 2) (q := 2)
    hk.aestronglyMeasurable hf.aestronglyMeasurable s
  have hB :
      ‖(lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E)‖ₑ ≤ 1 :=
    opENorm_lsmul_le
  have h' :
      ‖(k ⋆[lsmul ℂ ℂ] f) s‖ₑ ≤
        eLpNorm k 2 volume * eLpNorm f 2 volume := by
    refine h.trans ?_
    calc
      _ ≤ 1 * eLpNorm k 2 volume *
          eLpNorm f 2 volume :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity)
      _ = _ := by rw [one_mul]
  simpa only [toReal_enorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top
        hk.eLpNorm_ne_top hf.eLpNorm_ne_top) h'

/-- Independence of both representatives. -/
theorem l2Kernel_convolution_congr
    {k k' : ℝ → ℂ} {f g : ℝ → E}
    (hk : k =ᵐ[volume] k')
    (hf : f =ᵐ[volume] g) :
    k ⋆[lsmul ℂ ℂ] f = k' ⋆[lsmul ℂ ℂ] g :=
  convolution_congr (lsmul ℂ ℂ) hk hf

theorem l2Kernel_convolution_sub
    {k : ℝ → ℂ} {f g : ℝ → E}
    (hk : MemLp k 2 volume)
    (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    k ⋆[lsmul ℂ ℂ] (f - g) =
      (k ⋆[lsmul ℂ ℂ] f) -
        (k ⋆[lsmul ℂ ℂ] g) := by
  funext s
  simp only [convolution_lsmul_swap,
    Pi.sub_apply, smul_sub]
  exact integral_sub
    (l2Kernel_row_integrable hk hf s)
    (l2Kernel_row_integrable hk hg s)

/-- Fixed-cutoff evaluations are uniformly Lipschitz. -/
theorem l2Kernel_convolution_eval_lipschitz
    {k : ℝ → ℂ}
    (hk : MemLp k 2 volume) (s : ℝ) :
    LipschitzWith ‖hk.toLp k‖₊
      (fun F : Lp E 2 (volume : Measure ℝ) =>
        (k ⋆[lsmul ℂ ℂ] (F : ℝ → E)) s) := by
  apply LipschitzWith.of_dist_le_mul
  intro F G
  have hc : k ⋆[lsmul ℂ ℂ] (⇑(F - G)) =
      k ⋆[lsmul ℂ ℂ]
        ((F : ℝ → E) - (G : ℝ → E)) :=
    l2Kernel_convolution_congr
      Filter.EventuallyEq.rfl (Lp.coeFn_sub F G)
  have h := l2Kernel_convolution_pointwise_bound
    hk (Lp.memLp (F - G)) s
  rw [hc, l2Kernel_convolution_sub hk
    (Lp.memLp F) (Lp.memLp G)] at h
  change dist
    ((k ⋆[lsmul ℂ ℂ] (F : ℝ → E)) s)
    ((k ⋆[lsmul ℂ ℂ] (G : ℝ → E)) s) ≤
      ‖hk.toLp k‖ * dist F G
  rw [Lp.norm_toLp]
  simp only [dist_eq_norm, Lp.norm_def]
  simpa only [Pi.sub_apply] using h

end Nuttall.DeficitI
