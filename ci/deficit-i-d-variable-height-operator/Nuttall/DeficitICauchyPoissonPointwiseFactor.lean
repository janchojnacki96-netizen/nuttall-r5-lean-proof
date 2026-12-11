import Nuttall.DeficitICauchyNormalStrongLimit
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise Poisson factorization of the normalized flat Cauchy row

The Poisson kernel used by the flat operators has half mass. The factor
two is therefore essential. Continuity in the evaluation coordinate
upgrades the spectral almost-everywhere identity to an identity at every
point, before the height and coordinate are allowed to vary.
-/

noncomputable section

open MeasureTheory FourierTransform Filter
open scoped FourierTransform Convolution ENNReal

namespace Nuttall.DeficitI

/-- Continuous evaluation in the physical row coordinate for an L²
kernel and L² density. Translate the density and use the checked
fixed-row Lipschitz bound in that density. -/
theorem cauchyL2Kernel_convolution_continuous {k : ℝ → ℂ}
    (hk : MemLp k 2 volume) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (F : ℝ → ℂ)) := by
  let tr (s : ℝ) : C(ℝ, ℝ) := ⟨fun t => s+t, continuous_const.add continuous_id⟩
  have htr : Continuous tr := ContinuousMap.continuous_of_continuous_uncurry tr (by
    change Continuous (fun p : ℝ × ℝ => p.1+p.2)
    exact continuous_fst.add continuous_snd)
  have hpres (s : ℝ) : MeasurePreserving (tr s) volume volume :=
    measurePreserving_add_left volume s
  let U (s : ℝ) := Lp.compMeasurePreserving (tr s) (hpres s) F
  have hUc : Continuous U :=
    (continuous_const : Continuous (fun _ : ℝ => F)).compMeasurePreservingLp htr hpres
      ENNReal.ofNat_ne_top
  let H (f : Lp ℂ 2 (volume : Measure ℝ)) :=
    (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : ℝ → ℂ)) 0
  have hH : Continuous H := (l2Kernel_convolution_eval_lipschitz (E := ℂ) hk 0).continuous
  have he (s : ℝ) : H (U s) = (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (F : ℝ → ℂ)) s := by
    have hU : (U s : ℝ → ℂ) =ᵐ[volume] fun t => F (s+t) :=
      Lp.coeFn_compMeasurePreserving F (hpres s)
    simp only [H, convolution_lsmul_swap]
    calc
      _ = ∫ t, k (-t) • F (s+t) := by
        apply integral_congr_ae
        filter_upwards [hU] with t ht
        rw [ht,zero_sub]
      _ = _ := by
        have he' := (hpres s).integral_comp (measurableEmbedding_addLeft s)
          (fun t => k (s-t) • F t)
        change (∫ t, k (s-(s+t)) • F (s+t)) = ∫ t, k (s-t) • F t at he'
        have hs (t : ℝ) : s-(s+t) = -t := by ring
        simpa only [hs] using he'
  have hE : H ∘ U = k ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (F : ℝ → ℂ) := funext he
  rw [← hE]
  exact hH.comp hUc

/-- Exact fixed-height spectral factorization. The boundary factor already
includes the signs p, q; the Poisson factor has half mass. -/
theorem cauchyNormalOperator_poisson_factor (h : ℝ) (p q : ℂ)
    (F : Lp ℂ 2 (volume : Measure ℝ)) :
    cauchyNormalOperator h p q F =
      (2 : ℂ) • cauchyNormalOperator h 1 0 (cauchyNormalOperator 0 p q F) := by
  let G := cauchyNormalOperator 0 p q F
  let Q := cauchyNormalOperator h 1 0 G
  change cauchyNormalOperator h p q F = (2 : ℂ) • Q
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (Lp.fourierTransformₗᵢ ℝ ℂ) _ = (Lp.fourierTransformₗᵢ ℝ ℂ) ((2 : ℂ) • Q)
  rw [map_smul]
  change 𝓕 (cauchyNormalOperator h p q F) = (2 : ℂ) • (𝓕 Q)
  apply Lp.ext
  filter_upwards [cauchyNormalOperator_fourier_ae h p q F,
    cauchyNormalOperator_fourier_ae h 1 0 G, cauchyNormalOperator_zero_fourier_ae p q F,
    Lp.coeFn_smul (2 : ℂ) (𝓕 Q)] with ξ hx hy hz hs
  rw [hx,hs]
  change cauchyNormalSymbol (max h 0) p q ξ • (𝓕 F) ξ =
    (2 : ℂ) • (𝓕 (cauchyNormalOperator h 1 0 G)) ξ
  rw [hy]
  change _ = (2 : ℂ) • (cauchyNormalSymbol (max h 0) 1 0 ξ •
    (𝓕 (cauchyNormalOperator 0 p q F)) ξ)
  rw [hz]
  simp only [cauchyNormalSymbol,zero_mul,add_zero,smul_eq_mul]
  ring

/-- Pointwise all-row form, with the original Cauchy kernel and both
physical signs. The fixed positive h and position x may thus be
substituted pointwise; no assertion about a variable-height norm is made. -/
theorem cauchyNormal_full_eq_twicePoisson_pointwise {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    (F : Lp ℂ 2 (volume : Measure ℝ)) :
    let k : ℝ → ℂ := fun u =>
      (σ / (((2*Real.pi : ℝ) : ℂ)*Complex.I)) *
        (-(u : ℂ)-(↑(τ*h) : ℂ)*Complex.I)⁻¹
    let p : ℝ → ℂ := fun u => (cauchyNormalPoisson h u : ℂ)
    let G := cauchyNormalOperator 0 (σ*(τ : ℂ)) σ F
    ∀ x : ℝ, (k ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (F : ℝ → ℂ)) x =
      (2 : ℂ) • (p ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (G : ℝ → ℂ)) x := by
  intro k p G
  let X : ℝ → ℂ := k ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (F : ℝ → ℂ)
  let Y : ℝ → ℂ := p ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (G : ℝ → ℂ)
  obtain ⟨hk,_⟩ := cauchyNormal_full_fourier_L2 hh σ τ hτ
  obtain ⟨hp,_⟩ := cauchyNormalPoisson_fourier_L2 hh
  obtain ⟨hx,hX⟩ := (cauchyNormal_full_physical hh σ τ hτ F).2
  obtain ⟨hy,hY⟩ := (cauchyNormalPoisson_physical hh G).2
  have hXa : (cauchyNormalOperator h (σ*(τ : ℂ)) σ F : ℝ → ℂ) =ᵐ[volume] X := by
    rw [← hX]
    exact hx.coeFn_toLp
  have hYa : (cauchyNormalOperator h 1 0 G : ℝ → ℂ) =ᵐ[volume] Y := by
    rw [← hY]
    exact hy.coeFn_toLp
  have hEa : X =ᵐ[volume] fun x => (2 : ℂ) • Y x := by
    filter_upwards [hXa,hYa,Lp.coeFn_smul (2 : ℂ) (cauchyNormalOperator h 1 0 G)]
      with x ha hb hs
    change X x = (2 : ℂ) • Y x
    change ((2 : ℂ) • cauchyNormalOperator h 1 0 G) x =
      (2 : ℂ) • cauchyNormalOperator h 1 0 G x at hs
    calc
      X x = cauchyNormalOperator h (σ*(τ : ℂ)) σ F x := ha.symm
      _ = ((2 : ℂ) • cauchyNormalOperator h 1 0 G) x :=
        congrArg (fun f : Lp ℂ 2 (volume : Measure ℝ) => f x)
          (cauchyNormalOperator_poisson_factor h (σ*(τ : ℂ)) σ F)
      _ = (2 : ℂ) • cauchyNormalOperator h 1 0 G x := hs
      _ = (2 : ℂ) • Y x := congrArg ((2 : ℂ) • ·) hb
  have hXc : Continuous X := cauchyL2Kernel_convolution_continuous hk F
  have hYc : Continuous Y := cauchyL2Kernel_convolution_continuous hp G
  have hScale : Continuous (fun z : ℂ => (2 : ℂ) • z) :=
    continuous_const_smul (2 : ℂ)
  have hY₂c : Continuous (fun x : ℝ => (2 : ℂ) • Y x) := hScale.comp hYc
  exact congrFun (Measure.eq_of_ae_eq hEa hXc hY₂c)

end Nuttall.DeficitI
