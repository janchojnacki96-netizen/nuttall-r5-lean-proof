module

public import Nuttall.DeficitIHilbertPhysicalAll
public import Nuttall.DeficitIFourierInvL1L2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory ContinuousLinearMap FourierTransform Filter
open scoped FourierTransform Convolution ENNReal

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact ordinary-integral convolution identity.
The inverse transform of m need not be L¹. -/
theorem l1Symbol_convolution_eq_fourierInv
    {m : ℝ → ℂ} {f : ℝ → E}
    (hm : Integrable m volume)
    (hf : Integrable f volume) :
    (𝓕⁻ m : ℝ → ℂ) ⋆[lsmul ℂ ℂ] f =
      (𝓕⁻ (fun ξ => m ξ • 𝓕 f ξ) : ℝ → E) := by
  funext s

  let phase : ℝ → ℂ := fun ξ =>
    Complex.exp
      ((↑(2 * Real.pi * ξ * s) : ℂ) * Complex.I)

  let ms : ℝ → ℂ := fun ξ => phase ξ * m ξ

  have hp : Continuous phase := by
    dsimp [phase]
    fun_prop

  have hms : Integrable ms volume := by
    refine hm.norm.mono'
      (hp.aestronglyMeasurable.mul
        hm.aestronglyMeasurable) ?_
    refine ae_of_all _ (fun ξ => ?_)
    simp [ms, phase, norm_mul,
      Complex.norm_exp, Complex.mul_re]

  -- Modulation changes the inverse argument to s-t.
  have hshift (t : ℝ) :
      𝓕 ms t = 𝓕⁻ m (s - t) := by
    rw [Real.fourierInv_eq_fourier_neg]
    simp only [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    refine ae_of_all _ (fun ξ => ?_)
    dsimp only [ms, phase]
    simp only [smul_eq_mul]
    have he :
        -2 * Real.pi * ξ * t +
            2 * Real.pi * ξ * s =
          -2 * Real.pi * ξ * (-(s - t)) := by
      ring
    rw [← mul_assoc, ← Complex.exp_add,
      ← add_mul, ← Complex.ofReal_add, he]

  have hL : Continuous
      (fun p : ℝ × ℝ =>
        innerₗ ℝ p.1 p.2) := by
    simpa only [innerₗ_apply_apply] using
      (continuous_inner : Continuous
        (fun p : ℝ × ℝ =>
          inner ℝ p.1 p.2))

  -- Fubini, justified by L¹ integrability of ms and f.
  have hswap :=
    VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ)
      (μ := volume) (ν := volume)
      Real.continuous_fourierChar hL hms hf

  rw [flip_innerₗ] at hswap

  change
    (∫ t : ℝ, (𝓕 ms) t • f t) =
      ∫ ξ : ℝ, ms ξ • (𝓕 f) ξ at hswap

  rw [convolution_lsmul_swap]

  calc
    _ = ∫ t : ℝ, (𝓕 ms) t • f t := by
      simp_rw [hshift]

    _ = ∫ ξ : ℝ, ms ξ • (𝓕 f) ξ :=
      hswap

    _ = _ := by
      rw [Real.fourierInv_eq_fourier_neg,
        Real.fourier_real_eq_integral_exp_smul]

      apply integral_congr_ae
      refine ae_of_all _ (fun ξ => ?_)

      have he :
          2 * Real.pi * ξ * s =
            -2 * Real.pi * ξ * (-s) := by
        ring

      simp only [ms, phase, he, mul_smul]

/-- Core identification for an L² kernel whose L² Fourier
transform has an L¹ ∩ L∞ representative.

The physical kernel is NOT required to be L¹. -/
theorem l2Symbol_convolution_core_eq
    {k m : ℝ → ℂ}
    (hk : MemLp k 2 volume)
    (hm1 : Integrable m volume)
    (hmTop : MemLp m ⊤ volume)
    (hkm : ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (hk.toLp k)) ξ = m ξ)
    {f : ℝ → E}
    (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    (k ⋆[lsmul ℂ ℂ] f =
      (𝓕⁻ (fun ξ => m ξ • 𝓕 f ξ) : ℝ → E)) ∧
    ((⇑(l2FourierMultiplier hmTop
      (hf2.toLp f))) =ᵐ[volume]
        k ⋆[lsmul ℂ ℂ] f) := by

  -- The symbol is in L² by Plancherel and hkm.
  have hm2 : MemLp m 2 volume :=
    (memLp_congr_ae hkm).mp
      (Lp.memLp (𝓕 (hk.toLp k)))

  have hmk :
      𝓕 (hk.toLp k) = hm2.toLp m :=
    Lp.ext
      (Filter.EventuallyEq.trans
        hkm hm2.coeFn_toLp.symm)

  have hinv :
      𝓕⁻ (hm2.toLp m) = hk.toLp k := by
    rw [← hmk, fourierInv_fourier_eq]

  -- Recover the genuine spatial kernel a.e.
  have hkinv :
      k =ᵐ[volume] (𝓕⁻ m : ℝ → ℂ) := by
    have h := fourierInv_L1_L2_ae_eq hm1 hm2
    rw [hinv] at h
    exact Filter.EventuallyEq.trans
      hk.coeFn_toLp.symm h

  let v : ℝ → E :=
    fun ξ => m ξ • 𝓕 f ξ

  have hfhat : MemLp (𝓕 f) 2 volume :=
    fourier_L1_L2_memLp hf1 hf2

  -- Hölder L² × L² → L¹.
  have hv1 : Integrable v volume :=
    memLp_one_iff_integrable.mp
      (hm2.smul hfhat)

  -- Hölder L∞ × L² → L².
  have hv2 : MemLp v 2 volume :=
    hmTop.smul hfhat

  have hphysical :
      k ⋆[lsmul ℂ ℂ] f =
        (𝓕⁻ v : ℝ → E) := by
    calc
      _ = (𝓕⁻ m : ℝ → ℂ) ⋆[lsmul ℂ ℂ] f :=
        l2Kernel_convolution_congr
          hkinv Filter.EventuallyEq.rfl
      _ = _ :=
        l1Symbol_convolution_eq_fourierInv hm1 hf1

  let F : Lp E 2 (volume : Measure ℝ) :=
    hf2.toLp f

  let A : Lp E 2 (volume : Measure ℝ) :=
    l2FourierMultiplier hmTop F

  have hprod :
      𝓕 A = hv2.toLp v := by
    apply Lp.ext
    filter_upwards [
      l2FourierMultiplier_ae hmTop F,
      fourier_L1_L2_ae_eq hf1 hf2,
      hv2.coeFn_toLp]
      with ξ ha hF hv

    change (𝓕 A) ξ = (hv2.toLp v) ξ
    rw [hv, ha]
    dsimp only [v]
    rw [hF]

  have hAinv :
      A = 𝓕⁻ (hv2.toLp v) := by
    rw [← hprod, fourierInv_fourier_eq]

  refine ⟨hphysical, ?_⟩

  change (⇑A) =ᵐ[volume]
    k ⋆[lsmul ℂ ℂ] f

  rw [hphysical, hAinv]

  exact fourierInv_L1_L2_ae_eq hv1 hv2

end Nuttall.DeficitI

