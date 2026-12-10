module

public import Nuttall.DeficitICauchyNormalKernels
public import Nuttall.DeficitIFourierInvL1L2
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set FourierTransform
open scoped FourierTransform ENNReal

/-- Common exponential decay of the normal multipliers. -/
@[expose] def cauchyNormalDecay (h ξ : ℝ) : ℂ :=
  (Real.exp (-(2 * Real.pi * h) * |ξ|) : ℂ)

private theorem cauchyNormalHalfSymbol_pos
    (h : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    cauchyNormalHalfSymbol h ξ =
      (Real.exp (-(2 * Real.pi * h) * ξ) : ℂ) := by
  rw [cauchyNormalHalfSymbol,
    Set.indicator_of_mem
      (show ξ ∈ Ioi (0 : ℝ) from hξ),
    ← Complex.ofReal_mul,
    ← Complex.ofReal_exp]

private theorem cauchyNormalHalfSymbol_nonpos
    (h : ℝ) {ξ : ℝ} (hξ : ξ ≤ 0) :
    cauchyNormalHalfSymbol h ξ = 0 := by
  rw [cauchyNormalHalfSymbol,
    Set.indicator_of_notMem
      (show ξ ∉ Ioi (0 : ℝ) from not_lt.mpr hξ)]

/-- Exact frequency-side recombination away from zero. -/
private theorem cauchyNormalHalfSymbols_linear
    (h ξ : ℝ) (hξ : ξ ≠ 0) (p q : ℂ) :
    ((p + q) / 2) * cauchyNormalHalfSymbol h ξ +
      ((p - q) / 2) * cauchyNormalHalfSymbol h (-ξ) =
        ((p + q * (Real.sign ξ : ℂ)) / 2) *
          cauchyNormalDecay h ξ := by
  rcases lt_or_gt_of_ne hξ with hn | hp
  · rw [cauchyNormalHalfSymbol_nonpos h hn.le,
      cauchyNormalHalfSymbol_pos h (neg_pos.mpr hn),
      cauchyNormalDecay, abs_of_neg hn,
      Real.sign_of_neg hn]
    simp only [Complex.ofReal_neg, Complex.ofReal_one,
      mul_zero, zero_add, mul_neg, mul_one]
    <;> ring
  · rw [cauchyNormalHalfSymbol_pos h hp,
      cauchyNormalHalfSymbol_nonpos h
        (neg_nonpos.mpr hp.le),
      cauchyNormalDecay, abs_of_pos hp,
      Real.sign_of_pos hp]
    simp only [Complex.ofReal_one, mul_one,
      mul_zero, add_zero]

/-- Every linear combination of the Poisson and odd kernels
belongs to L², with its exact forward L² Fourier transform.

Membership is obtained from the inverse Fourier transform
of an L¹ ∩ L² multiplier. -/
theorem cauchyNormal_linear_fourier
    {h : ℝ} (hh : 0 < h) (p q : ℂ) :
    ∃ hk : MemLp
        (fun x : ℝ =>
          p * (cauchyNormalPoisson h x : ℂ) +
            q * cauchyNormalOdd h x) 2 volume,
      ∀ᵐ ξ ∂(volume : Measure ℝ),
        (𝓕 (hk.toLp _)) ξ =
          ((p + q * (Real.sign ξ : ℂ)) / 2) *
            cauchyNormalDecay h ξ := by
  let bp : ℝ → ℂ := cauchyNormalHalfSymbol h
  let bm : ℝ → ℂ := fun ξ => bp (-ξ)

  have hp1 : Integrable bp volume :=
    cauchyNormalHalfSymbol_integrable hh

  have hp2 : MemLp bp 2 volume :=
    cauchyNormalHalfSymbol_memLp_two hh

  -- Reflection preserves Lebesgue measure.
  have hreflect :
      MeasurePreserving (fun ξ : ℝ => -ξ)
        volume volume :=
    (LinearIsometryEquiv.neg ℝ
      (E := ℝ)).measurePreserving

  have hm1 : Integrable bm volume :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hp1).comp_measurePreserving hreflect)

  have hm2 : MemLp bm 2 volume :=
    hp2.comp_measurePreserving hreflect

  let Bp : Lp ℂ 2 (volume : Measure ℝ) :=
    hp2.toLp bp

  let Bm : Lp ℂ 2 (volume : Measure ℝ) :=
    hm2.toLp bm

  -- Apply the verified inverse L¹/L² bridge twice.
  have hplus :
      ∀ᵐ x ∂(volume : Measure ℝ),
        (𝓕⁻ Bp) x =
          (cauchyNormalPoisson h x : ℂ) +
            cauchyNormalOdd h x := by
    filter_upwards [
      fourierInv_L1_L2_ae_eq hp1 hp2]
      with x hx
    exact hx.trans
      (cauchyNormalHalfSymbol_fourierInv hh x)

  have hminus :
      ∀ᵐ x ∂(volume : Measure ℝ),
        (𝓕⁻ Bm) x =
          (cauchyNormalPoisson h x : ℂ) -
            cauchyNormalOdd h x := by
    filter_upwards [
      fourierInv_L1_L2_ae_eq hm1 hm2]
      with x hx
    exact hx.trans
      (cauchyNormalHalfSymbol_reflect_fourierInv hh x)

  let a : ℂ := (p + q) / 2
  let b : ℂ := (p - q) / 2

  let S : Lp ℂ 2 (volume : Measure ℝ) :=
    a • Bp + b • Bm

  let K : ℝ → ℂ := fun x =>
    p * (cauchyNormalPoisson h x : ℂ) +
      q * cauchyNormalOdd h x

  have hlin :
      𝓕⁻ S =
        a • (𝓕⁻ Bp) + b • (𝓕⁻ Bm) := by
    simp only [S, fourierInv_add, fourierInv_smul]

  have hK :
      ((𝓕⁻ S : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] K := by
    rw [hlin]
    filter_upwards [
      Lp.coeFn_add
        (a • (𝓕⁻ Bp)) (b • (𝓕⁻ Bm)),
      Lp.coeFn_smul a (𝓕⁻ Bp),
      Lp.coeFn_smul b (𝓕⁻ Bm),
      hplus, hminus]
      with x hadd ha hb hp hm

    simp only [Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hadd ha hb

    rw [hadd, ha, hb, hp, hm]
    dsimp [K, a, b]
    ring

  -- Genuine L² membership, not a hypothesis.
  have hk : MemLp K 2 volume :=
    (memLp_congr_ae hK).mp
      (Lp.memLp (𝓕⁻ S))

  have hclass : 𝓕⁻ S = hk.toLp K :=
    Lp.ext (hK.trans hk.coeFn_toLp.symm)

  refine ⟨hk, ?_⟩

  change
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (hk.toLp K)) ξ =
        ((p + q * (Real.sign ξ : ℂ)) / 2) *
          cauchyNormalDecay h ξ

  -- Return to the FORWARD transform.
  rw [← hclass, fourier_fourierInv_eq]

  change
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      (a • Bp + b • Bm) ξ =
        ((p + q * (Real.sign ξ : ℂ)) / 2) *
          cauchyNormalDecay h ξ

  have hBp : (⇑Bp) =ᵐ[volume] bp :=
    hp2.coeFn_toLp

  have hBm : (⇑Bm) =ᵐ[volume] bm :=
    hm2.coeFn_toLp

  filter_upwards [
    Lp.coeFn_add (a • Bp) (b • Bm),
    Lp.coeFn_smul a Bp,
    Lp.coeFn_smul b Bm,
    hBp, hBm,
    (volume : Measure ℝ).ae_ne 0]
    with ξ hadd ha hb hp hm hξ

  simp only [Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hadd ha hb

  rw [hadd, ha, hb, hp, hm]

  exact cauchyNormalHalfSymbols_linear
    h ξ hξ p q

/-- Poisson part: half of the usual Poisson multiplier. -/
theorem cauchyNormalPoisson_fourier_L2
    {h : ℝ} (hh : 0 < h) :
    ∃ hp : MemLp
        (fun x : ℝ =>
          (cauchyNormalPoisson h x : ℂ)) 2 volume,
      ∀ᵐ ξ ∂(volume : Measure ℝ),
        (𝓕 (hp.toLp _)) ξ =
          (1 / 2 : ℂ) * cauchyNormalDecay h ξ := by
  simpa only [one_mul, zero_mul, add_zero] using
    cauchyNormal_linear_fourier hh (1 : ℂ) 0

/-- Odd part: signed half multiplier. -/
theorem cauchyNormalOdd_fourier_L2
    {h : ℝ} (hh : 0 < h) :
    ∃ hq : MemLp
        (cauchyNormalOdd h) 2 volume,
      ∀ᵐ ξ ∂(volume : Measure ℝ),
        (𝓕 (hq.toLp _)) ξ =
          ((Real.sign ξ : ℂ) / 2) *
            cauchyNormalDecay h ξ := by
  simpa only [zero_mul, one_mul, zero_add] using
    cauchyNormal_linear_fourier hh (0 : ℂ) 1

/-- Full physical normal kernel.
τ = ±1 is the normal side.
σ = ±1 gives the two contour orientations;
the statement also permits arbitrary scalar σ. -/
theorem cauchyNormal_full_fourier_L2
    {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ)
    (hτ : τ = 1 ∨ τ = -1) :
    let k : ℝ → ℂ := fun x =>
      (σ / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) *
        (-(x : ℂ) -
          (↑(τ * h) : ℂ) * Complex.I)⁻¹
    ∃ hk : MemLp k 2 volume,
      ∀ᵐ ξ ∂(volume : Measure ℝ),
        (𝓕 (hk.toLp k)) ξ =
          (σ / 2) *
            ((Real.sign ξ : ℂ) + (τ : ℂ)) *
              cauchyNormalDecay h ξ := by
  dsimp only

  let k : ℝ → ℂ := fun x =>
    (σ / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) *
      (-(x : ℂ) -
        (↑(τ * h) : ℂ) * Complex.I)⁻¹

  let g : ℝ → ℂ := fun x =>
    (σ * (τ : ℂ)) *
      (cauchyNormalPoisson h x : ℂ) +
        σ * cauchyNormalOdd h x

  have hsplit : g = k := by
    funext x
    dsimp [g, k]
    rw [cauchyNormal_kernel_split hh σ τ x hτ]
    ring

  obtain ⟨hg, hF⟩ :=
    cauchyNormal_linear_fourier
      hh (σ * (τ : ℂ)) σ

  have hg' : MemLp g 2 volume := hg

  have hk : MemLp k 2 volume :=
    hsplit ▸ hg'

  have hLp :
      hk.toLp k = hg'.toLp g :=
    hk.toLp_congr hg'
      (ae_of_all _
        (fun x => congrFun hsplit.symm x))

  refine ⟨hk, ?_⟩
  change
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (hk.toLp k)) ξ =
        (σ / 2) *
          ((Real.sign ξ : ℂ) + (τ : ℂ)) *
            cauchyNormalDecay h ξ

  rw [hLp]

  filter_upwards [hF] with ξ hξ

  rw [hξ]
  ring

end Nuttall.DeficitI

