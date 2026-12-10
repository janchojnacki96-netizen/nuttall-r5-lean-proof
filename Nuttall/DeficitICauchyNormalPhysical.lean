module

public import Nuttall.DeficitICauchyNormalFourier
public import Nuttall.DeficitIL2KernelConvolutionAll
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory ContinuousLinearMap FourierTransform Set Filter
open scoped FourierTransform Convolution ENNReal

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Integrability of the common exponential envelope,
obtained from the two already verified half-line symbols. -/
theorem cauchyNormalDecay_integrable
    {h : ℝ} (hh : 0 < h) :
    Integrable (cauchyNormalDecay h) volume := by
  have hp := cauchyNormalHalfSymbol_integrable hh

  have hreflect :
      MeasurePreserving (fun ξ : ℝ => -ξ)
        volume volume :=
    (LinearIsometryEquiv.neg ℝ
      (E := ℝ)).measurePreserving

  have hn : Integrable
      (fun ξ : ℝ =>
        cauchyNormalHalfSymbol h (-ξ)) volume :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hp).comp_measurePreserving hreflect)

  refine (hp.add hn).congr ?_

  filter_upwards [(volume : Measure ℝ).ae_ne 0]
    with ξ hξ

  change
    cauchyNormalHalfSymbol h ξ +
      cauchyNormalHalfSymbol h (-ξ) =
        cauchyNormalDecay h ξ

  rcases lt_or_gt_of_ne hξ with hneg | hpos

  · have hnot : ξ ∉ Ioi (0 : ℝ) :=
      not_lt.mpr hneg.le

    have hmem : -ξ ∈ Ioi (0 : ℝ) :=
      neg_pos.mpr hneg

    simp only [cauchyNormalHalfSymbol,
      Set.indicator_of_notMem hnot,
      Set.indicator_of_mem hmem,
      zero_add, cauchyNormalDecay,
      abs_of_neg hneg]

    rw [← Complex.ofReal_mul,
      ← Complex.ofReal_exp]

  · have hmem : ξ ∈ Ioi (0 : ℝ) := hpos

    have hnot : -ξ ∉ Ioi (0 : ℝ) :=
      not_lt.mpr (neg_nonpos.mpr hpos.le)

    simp only [cauchyNormalHalfSymbol,
      Set.indicator_of_mem hmem,
      Set.indicator_of_notMem hnot,
      add_zero, cauchyNormalDecay,
      abs_of_pos hpos]

    rw [← Complex.ofReal_mul,
      ← Complex.ofReal_exp]

theorem cauchyNormalDecay_norm_le_one
    {h : ℝ} (hh : 0 ≤ h) (ξ : ℝ) :
    ‖cauchyNormalDecay h ξ‖ ≤ 1 := by
  rw [cauchyNormalDecay, Complex.norm_real,
    Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

  apply Real.exp_le_one_iff.mpr

  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr
      (by positivity : 0 ≤ 2 * Real.pi * h))
    (abs_nonneg ξ)

/-- General normal multiplier. -/
@[expose] def cauchyNormalSymbol (h : ℝ) (p q : ℂ) :
    ℝ → ℂ :=
  fun ξ =>
    ((p + q * (Real.sign ξ : ℂ)) / 2) *
      cauchyNormalDecay h ξ

private theorem normalSign_norm_le_one (ξ : ℝ) :
    ‖(Real.sign ξ : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases Real.sign_apply_eq ξ with hn | hz | hp
  · simp [hn]
  · simp [hz]
  · simp [hp]

theorem cauchyNormalSymbol_factor_norm_le
    (p q : ℂ) (ξ : ℝ) :
    ‖(p + q * (Real.sign ξ : ℂ)) / 2‖ ≤
      (‖p‖ + ‖q‖) / 2 := by

  have hq :
      ‖q * (Real.sign ξ : ℂ)‖ ≤ ‖q‖ := by
    rw [norm_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        (normalSign_norm_le_one ξ)
        (norm_nonneg q)

  rw [norm_div, Complex.norm_two]

  exact div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans
      (add_le_add le_rfl hq))
    (by norm_num)

theorem cauchyNormalSymbol_measurable
    (h : ℝ) (p q : ℂ) :
    Measurable (cauchyNormalSymbol h p q) := by

  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite
      (measurableSet_lt
        measurable_id measurable_const)
      measurable_const
      (Measurable.ite
        (measurableSet_lt
          measurable_const measurable_id)
        measurable_const measurable_const)

  have hsc :
      Measurable (fun ξ : ℝ =>
        (Real.sign ξ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hs

  have hc :
      Measurable (fun ξ : ℝ =>
        (p + q * (Real.sign ξ : ℂ)) / 2) :=
    (measurable_const.add
      (measurable_const.mul hsc)).div
        measurable_const

  have hd : Continuous (cauchyNormalDecay h) := by
    unfold cauchyNormalDecay
    fun_prop

  exact hc.mul hd.measurable

/-- Integrability holds for positive normal distance.
No L¹ assumption on the spatial odd kernel. -/
theorem cauchyNormalSymbol_integrable
    {h : ℝ} (hh : 0 < h) (p q : ℂ) :
    Integrable (cauchyNormalSymbol h p q) volume := by

  refine ((cauchyNormalDecay_integrable hh).norm.const_mul ((‖p‖ + ‖q‖) / 2)).mono'
      (cauchyNormalSymbol_measurable h p q).aestronglyMeasurable ?_

  refine ae_of_all _ (fun ξ => ?_)

  unfold cauchyNormalSymbol
  rw [norm_mul]

  exact mul_le_mul_of_nonneg_right
    (cauchyNormalSymbol_factor_norm_le p q ξ)
    (norm_nonneg _)

/-- Uniform multiplier bound, including h=0. -/
theorem cauchyNormalSymbol_norm_le
    {h : ℝ} (hh : 0 ≤ h)
    (p q : ℂ) (ξ : ℝ) :
    ‖cauchyNormalSymbol h p q ξ‖ ≤
      (‖p‖ + ‖q‖) / 2 := by

  unfold cauchyNormalSymbol
  rw [norm_mul]

  calc
    _ ≤ ((‖p‖ + ‖q‖) / 2) *
          ‖cauchyNormalDecay h ξ‖ :=
      mul_le_mul_of_nonneg_right
        (cauchyNormalSymbol_factor_norm_le p q ξ)
        (norm_nonneg _)

    _ ≤ ((‖p‖ + ‖q‖) / 2) * 1 :=
      mul_le_mul_of_nonneg_left
        (cauchyNormalDecay_norm_le_one hh ξ)
        (by positivity)

    _ = _ := mul_one _

theorem cauchyNormalSymbol_memLp_top
    {h : ℝ} (hh : 0 ≤ h) (p q : ℂ) :
    MemLp (cauchyNormalSymbol h p q) ⊤ volume :=
  memLp_top_of_bound
    (cauchyNormalSymbol_measurable h p q).aestronglyMeasurable
    ((‖p‖ + ‖q‖) / 2)
    (ae_of_all _
      (cauchyNormalSymbol_norm_le hh p q))

/-- Total parameter family. Clamping does not change
the physical operator at any positive distance. -/
@[expose] def cauchyNormalOperator
    (h : ℝ) (p q : ℂ) :
    Lp E 2 (volume : Measure ℝ) →L[ℂ]
      Lp E 2 (volume : Measure ℝ) :=
  l2FourierMultiplier
    (cauchyNormalSymbol_memLp_top
      (h := max h 0) (le_max_right h 0) p q)

theorem cauchyNormalOperator_fourier_ae
    (h : ℝ) (p q : ℂ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (cauchyNormalOperator h p q F)) ξ =
        cauchyNormalSymbol (max h 0) p q ξ •
          (𝓕 F) ξ :=
  l2FourierMultiplier_ae _ F

theorem cauchyNormalOperator_norm_le
    (h : ℝ) (p q : ℂ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    ‖cauchyNormalOperator h p q F‖ ≤
      ((‖p‖ + ‖q‖) / 2) * ‖F‖ :=
  l2FourierMultiplier_norm_le
    (cauchyNormalSymbol_memLp_top
      (h := max h 0) (le_max_right h 0) p q)
    (cauchyNormalSymbol_norm_le
      (le_max_right h 0) p q) F

/-- Genuine spatial convolution for every L² input.
Reuse the established general convolution theorem. -/
theorem cauchyNormal_linear_physical
    {h : ℝ} (hh : 0 < h) (p q : ℂ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    let k : ℝ → ℂ := fun x =>
      p * (cauchyNormalPoisson h x : ℂ) +
        q * cauchyNormalOdd h x
    let g : ℝ → E :=
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
    (∀ s : ℝ,
      Integrable (fun t => k (s - t) • F t) volume) ∧
      ∃ hg : MemLp g 2 volume,
        hg.toLp g = cauchyNormalOperator h p q F := by

  dsimp only

  obtain ⟨hk, hF⟩ :=
    cauchyNormal_linear_fourier hh p q

  have hF' :
      ∀ᵐ ξ ∂(volume : Measure ℝ),
        (𝓕 (hk.toLp _)) ξ =
          cauchyNormalSymbol (max h 0) p q ξ := by
    simpa only [cauchyNormalSymbol,
      max_eq_left hh.le] using hF

  exact l2Symbol_convolution_all hk
    (cauchyNormalSymbol_integrable
      (hh.trans_le (le_max_left h 0)) p q)
    (cauchyNormalSymbol_memLp_top
      (le_max_right h 0) p q)
    hF' F

theorem cauchyNormalPoisson_physical
    {h : ℝ} (hh : 0 < h)
    (F : Lp E 2 (volume : Measure ℝ)) :
    let k : ℝ → ℂ := fun x =>
      (cauchyNormalPoisson h x : ℂ)
    let g : ℝ → E :=
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
    (∀ s : ℝ,
      Integrable (fun t => k (s - t) • F t) volume) ∧
      ∃ hg : MemLp g 2 volume,
        hg.toLp g =
          cauchyNormalOperator h 1 0 F := by
  simpa only [one_mul, zero_mul, add_zero] using
    cauchyNormal_linear_physical hh (1 : ℂ) 0 F

theorem cauchyNormalOdd_physical
    {h : ℝ} (hh : 0 < h)
    (F : Lp E 2 (volume : Measure ℝ)) :
    let k := cauchyNormalOdd h
    let g : ℝ → E :=
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
    (∀ s : ℝ,
      Integrable (fun t => k (s - t) • F t) volume) ∧
      ∃ hg : MemLp g 2 volume,
        hg.toLp g =
          cauchyNormalOperator h 0 1 F := by
  simpa only [zero_mul, one_mul, zero_add] using
    cauchyNormal_linear_physical hh (0 : ℂ) 1 F

/-- Exact full physical Cauchy kernel,
for both normal sides and both orientations. -/
theorem cauchyNormal_full_physical
    {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ)
    (hτ : τ = 1 ∨ τ = -1)
    (F : Lp E 2 (volume : Measure ℝ)) :
    let k : ℝ → ℂ := fun x =>
      (σ / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) *
        (-(x : ℂ) -
          (↑(τ * h) : ℂ) * Complex.I)⁻¹
    let g : ℝ → E :=
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
    (∀ s : ℝ,
      Integrable (fun t => k (s - t) • F t) volume) ∧
      ∃ hg : MemLp g 2 volume,
        hg.toLp g =
          cauchyNormalOperator h
            (σ * (τ : ℂ)) σ F := by

  dsimp only

  obtain ⟨hk, hF⟩ :=
    cauchyNormal_full_fourier_L2 hh σ τ hτ

  have hF' :
      ∀ᵐ ξ ∂(volume : Measure ℝ),
        (𝓕 (hk.toLp _)) ξ =
          cauchyNormalSymbol (max h 0)
            (σ * (τ : ℂ)) σ ξ := by
    filter_upwards [hF] with ξ hx
    rw [hx, cauchyNormalSymbol,
      max_eq_left hh.le]
    ring

  exact l2Symbol_convolution_all hk
    (cauchyNormalSymbol_integrable
      (hh.trans_le (le_max_left h 0))
      (σ * (τ : ℂ)) σ)
    (cauchyNormalSymbol_memLp_top
      (le_max_right h 0)
      (σ * (τ : ℂ)) σ)
    hF' F

theorem cauchyNormal_full_operator_norm_le
    (h : ℝ) (σ : ℂ) (τ : ℝ)
    (hτ : τ = 1 ∨ τ = -1)
    (F : Lp E 2 (volume : Measure ℝ)) :
    ‖cauchyNormalOperator h
      (σ * (τ : ℂ)) σ F‖ ≤
        ‖σ‖ * ‖F‖ := by

  have hτnorm : ‖(τ : ℂ)‖ = 1 := by
    rcases hτ with rfl | rfl <;> simp

  have hC :
      (‖σ * (τ : ℂ)‖ + ‖σ‖) / 2 =
        ‖σ‖ := by
    rw [norm_mul, hτnorm, mul_one]
    ring

  have hb :=
    cauchyNormalOperator_norm_le
      h (σ * (τ : ℂ)) σ F

  rwa [hC] at hb

end Nuttall.DeficitI

