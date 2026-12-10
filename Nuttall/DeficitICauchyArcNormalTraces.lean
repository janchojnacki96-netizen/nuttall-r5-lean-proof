import Nuttall.DeficitICauchyArcOperatorBounds
import Nuttall.DeficitICauchyNormalJump
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology

abbrev CauchyArcL2 := Lp ℂ 2 (volume : Measure ℝ)
abbrev CauchyArcOp := CauchyArcL2 →L[ℂ] CauchyArcL2

private theorem arcIndicator_norm_le
    {S : Set ℝ} (hS : MeasurableSet S) (f : CauchyArcL2) :
    ‖(MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)).toLp
      (S.indicator (f : ℝ → ℂ))‖ ≤ ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_indicator_le f hS.nullMeasurableSet)

/-- Keep the restricted interval in the same ambient L² space by extending
by zero. This projection has operator norm at most one. -/
def cauchyArcL2Projection (L : ℝ) : CauchyArcOp := by
  let S := Icc (0 : ℝ) L
  let hS : MeasurableSet S := measurableSet_Icc
  let F (f : CauchyArcL2) : CauchyArcL2 :=
    (MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)).toLp (S.indicator f)
  have hF (f : CauchyArcL2) : (F f : ℝ → ℂ) =ᵐ[volume] S.indicator f :=
    (MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)).coeFn_toLp
  let M : CauchyArcL2 →ₗ[ℂ] CauchyArcL2 :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hF (f+g), hF f, hF g, Lp.coeFn_add (F f) (F g), Lp.coeFn_add f g]
          with x hfg hf hg hfg' he
        change (F (f+g)) x = (F f + F g) x
        rw [hfg, hfg']
        change S.indicator (⇑(f+g)) x = F f x + F g x
        change ⇑(f+g) x = f x + g x at he
        rw [hf, hg]
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, he]
        · simp only [indicator_of_notMem hx, add_zero]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f), Lp.coeFn_smul c f]
          with x hcf hf hcf' he
        change (F (c • f)) x = (c • F f) x
        rw [hcf, hcf']
        change S.indicator (⇑(c • f)) x = c • F f x
        change ⇑(c • f) x = c • f x at he
        rw [hf]
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, indicator_of_mem hx, he]
        · simp only [indicator_of_notMem hx, smul_zero] }
  exact M.mkContinuous 1 (fun f => by
    change ‖F f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using arcIndicator_norm_le hS f)

theorem cauchyArcL2Projection_ae (L : ℝ) (f : CauchyArcL2) :
    (cauchyArcL2Projection L f : ℝ → ℂ) =ᵐ[volume] (Icc 0 L).indicator f :=
  (MemLp.indicator measurableSet_Icc.nullMeasurableSet (Lp.memLp f)).coeFn_toLp

theorem cauchyArcL2Projection_norm_le (L : ℝ) : ‖cauchyArcL2Projection L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [Lp.norm_def (cauchyArcL2Projection L f), Lp.norm_def f, one_mul,
    eLpNorm_congr_ae (cauchyArcL2Projection_ae L f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_indicator_le f measurableSet_Icc.nullMeasurableSet)

theorem cauchyArcL2Projection_idempotent (L : ℝ) :
    (cauchyArcL2Projection L).comp (cauchyArcL2Projection L) = cauchyArcL2Projection L := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [cauchyArcL2Projection_ae L f,
    cauchyArcL2Projection_ae L (cauchyArcL2Projection L f)] with s h1 h2
  change cauchyArcL2Projection L (cauchyArcL2Projection L f) s = cauchyArcL2Projection L f s
  rw [h2]
  by_cases hs : s ∈ Icc 0 L
  · rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hs, h1, indicator_of_notMem hs]

/-- Curvature and unit-speed assumptions for the *already parametrized*
short arc. No global contour construction is asserted. -/
structure CauchyArcData (γ v : ℝ → ℂ) (κ L : ℝ) : Prop where
  curvature_nonneg : 0 ≤ κ
  length_nonneg : 0 ≤ L
  short : κ * L ≤ 1
  curveDeriv : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x
  tangentDeriv : ∃ b : ℝ → ℂ,
    (∀ x ∈ Icc 0 L, HasDerivAt v (b x) x) ∧ (∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
  unit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1

variable {γ v : ℝ → ℂ} {κ L : ℝ}

theorem cauchyArcRemainderKernel_sq (D : CauchyArcData γ v κ L) (h s : ℝ) :
    Integrable (fun t : ℝ => ‖cauchyArcRemainderKernel γ v L h (s,t)‖ ^ 2) volume ∧
      (∫ t, ‖cauchyArcRemainderKernel γ v L h (s,t)‖ ^ 2) ≤ (3 * κ) ^ 2 * L := by
  obtain ⟨b, hv, hb⟩ := D.tangentDeriv
  have hm := cauchyArcRemainderKernel_measurable D.curvature_nonneg D.short D.curveDeriv hv hb D.unit h
  have hme : Measurable (fun t : ℝ => ‖cauchyArcRemainderKernel γ v L h (s,t)‖ ^ 2) :=
    (hm.comp (measurable_const.prodMk measurable_id)).norm.pow_const _
  let M : ℝ → ℝ := (Icc 0 L).indicator (fun _ => (3 * κ) ^ 2)
  have hM : Integrable M volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hpt (t : ℝ) : ‖cauchyArcRemainderKernel γ v L h (s,t)‖ ^ 2 ≤ M t := by
    by_cases hz : (s,t) ∈ cauchyArcSupport L
    · simp only [cauchyArcRemainderKernel, indicator_of_mem hz, M, indicator_of_mem hz.2.1]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (cauchyArcPhysicalError_bounds D.curvature_nonneg D.short hz.1 hz.2.1 hz.2.2
          D.curveDeriv hv hb D.unit h).2.2.1 _
    · simp only [cauchyArcRemainderKernel, indicator_of_notMem hz, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
      by_cases ht : t ∈ Icc 0 L
      · simpa only [M, indicator_of_mem ht] using sq_nonneg (3 * κ)
      · simp [M, indicator_of_notMem ht]
  have hI : Integrable (fun t : ℝ => ‖cauchyArcRemainderKernel γ v L h (s,t)‖ ^ 2) volume := by
    refine hM.mono' hme.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt t
  refine ⟨hI, (integral_mono hI hM hpt).trans_eq ?_⟩
  change (∫ t, (Icc 0 L).indicator (fun _ => (3 * κ) ^ 2) t) = _
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le D.length_nonneg, sub_zero, smul_eq_mul, mul_comm]

theorem cauchyArcRemainderKernel_integrable_mul (D : CauchyArcData γ v κ L)
    (h s : ℝ) (f : CauchyArcL2) :
    Integrable (fun t : ℝ => cauchyArcRemainderKernel γ v L h (s,t) * f t) volume := by
  obtain ⟨b, hv, hb⟩ := D.tangentDeriv
  have hm := cauchyArcRemainderKernel_measurable D.curvature_nonneg D.short D.curveDeriv hv hb D.unit h
  have hr : MemLp (fun t : ℝ => cauchyArcRemainderKernel γ v L h (s,t)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2
      (cauchyArcRemainderKernel_sq D h s).1
  exact hr.integrable_mul (Lp.memLp f)

private theorem cauchyArcRemainderOp_exists (D : CauchyArcData γ v κ L) (h : ℝ) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ 3 * κ * L ∧
      ∀ f, (T f : ℝ → ℂ) =ᵐ[volume] fun s =>
        ∫ t, cauchyArcRemainderKernel γ v L h (s,t) * f t := by
  obtain ⟨b, hv, hb⟩ := D.tangentDeriv
  have hm := cauchyArcRemainderKernel_measurable D.curvature_nonneg D.short D.curveDeriv hv hb D.unit h
  have hout (s : ℝ) (hs : s ∉ Icc 0 L) (t : ℝ) : cauchyArcRemainderKernel γ v L h (s,t) = 0 :=
    indicator_of_notMem (fun hz : (s,t) ∈ cauchyArcSupport L => hs hz.1) _
  obtain ⟨T, hbound, hT⟩ := cauchyArc_regular_operator_of_row_sq hm (mul_nonneg (sq_nonneg _) D.length_nonneg)
    D.length_nonneg hout (cauchyArcRemainderKernel_sq D h)
  refine ⟨T, hbound.trans_eq ?_, hT⟩
  rw [show (3 * κ) ^ 2 * L * L = (3 * κ * L) ^ 2 by ring, Real.sqrt_sq]
  exact mul_nonneg (mul_nonneg (by norm_num) D.curvature_nonneg) D.length_nonneg

/-- Bounded tangent-subtracted part, well-defined also at h=0. -/
def cauchyArcRemainderOp (D : CauchyArcData γ v κ L) (h : ℝ) :
    CauchyArcOp := (cauchyArcRemainderOp_exists D h).choose

theorem cauchyArcRemainderOp_ae (D : CauchyArcData γ v κ L) (h : ℝ) (f : CauchyArcL2) :
    (cauchyArcRemainderOp D h f : ℝ → ℂ) =ᵐ[volume] fun s =>
        ∫ t, cauchyArcRemainderKernel γ v L h (s,t) * f t :=
  (cauchyArcRemainderOp_exists D h).choose_spec.2 f

theorem cauchyArcRemainderOp_norm_le (D : CauchyArcData γ v κ L) (h : ℝ) :
    ‖cauchyArcRemainderOp D h‖ ≤ 3 * κ * L :=
  (cauchyArcRemainderOp_exists D h).choose_spec.1

theorem cauchyArcRemainderOp_diff_norm_le (D : CauchyArcData γ v κ L) (h : ℝ) :
    ‖cauchyArcRemainderOp D h - cauchyArcRemainderOp D 0‖ ≤ 14 * κ * √(L * |h|) := by
  obtain ⟨b, hv, hb⟩ := D.tangentDeriv
  obtain ⟨T, hT, hrep⟩ := cauchyArcNormalDifference_operator D.curvature_nonneg D.length_nonneg
      D.short D.curveDeriv hv hb D.unit h
  have he : cauchyArcRemainderOp D h - cauchyArcRemainderOp D 0 = T := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    change ((cauchyArcRemainderOp D h f - cauchyArcRemainderOp D 0 f : CauchyArcL2) : ℝ → ℂ)
      =ᵐ[volume] (T f : ℝ → ℂ)
    filter_upwards [Lp.coeFn_sub (cauchyArcRemainderOp D h f) (cauchyArcRemainderOp D 0 f),
      cauchyArcRemainderOp_ae D h f, cauchyArcRemainderOp_ae D 0 f, hrep f]
      with s hs hh h0 ht
    rw [hs, Pi.sub_apply, hh, h0, ht, ← integral_sub
      (cauchyArcRemainderKernel_integrable_mul D h s f)
      (cauchyArcRemainderKernel_integrable_mul D 0 s f)]
    simp only [cauchyArcNormalDifference, sub_mul]
  rwa [he]

theorem cauchyArcRemainderOp_tendsto_zero (D : CauchyArcData γ v κ L) (f : CauchyArcL2) :
    Tendsto (fun h => cauchyArcRemainderOp D h f) (𝓝 0) (𝓝 (cauchyArcRemainderOp D 0 f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun h : ℝ => 14 * κ * √(L * |h|) * ‖f‖) := by fun_prop
  refine squeeze_zero' (g := fun h : ℝ => 14 * κ * √(L * |h|) * ‖f‖)
    (Eventually.of_forall fun h => norm_nonneg _) ?_ ?_
  · refine Eventually.of_forall fun h => ?_
    change ‖(cauchyArcRemainderOp D h - cauchyArcRemainderOp D 0) f‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ f).trans <|
      mul_le_mul_of_nonneg_right (cauchyArcRemainderOp_diff_norm_le D h) (norm_nonneg _)
  · simpa only [abs_zero, mul_zero, Real.sqrt_zero, zero_mul] using (hc.continuousAt (x := (0 : ℝ))).tendsto

/-- Oriented Cauchy normalization: i times the positive normal points to
the left of the oriented arc. -/
def cauchyArcCauchyScale (σ : ℂ) : ℂ :=
  σ / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)

/-- Compressed flat part in the same Lebesgue space as the regular
remainder. At h=0 the flat block is defined by its verified multiplier. -/
def cauchyArcNormalOp (D : CauchyArcData γ v κ L) (σ : ℂ) (τ h : ℝ) :
    CauchyArcOp :=
  (cauchyArcL2Projection L).comp
      ((cauchyNormalOperator h (σ * (τ : ℂ)) σ).comp (cauchyArcL2Projection L)) +
    cauchyArcCauchyScale σ • cauchyArcRemainderOp D (τ * h)

/-- Strong limit approaching either normal side through positive h. -/
theorem cauchyArcNormalOp_strongLimit (D : CauchyArcData γ v κ L) (σ : ℂ) (τ : ℝ)
    (f : CauchyArcL2) :
    Tendsto (fun h => cauchyArcNormalOp D σ τ h f) (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyArcNormalOp D σ τ 0 f)) := by
  let P := cauchyArcL2Projection L
  have hf := cauchyNormal_full_strongLimit σ τ (P f)
  have hc := (P.continuous.tendsto _).comp hf
  have hr0 : Tendsto (fun h : ℝ => τ * h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc' : Continuous (fun h : ℝ => τ * h) := by fun_prop
    simpa only [mul_zero] using
      ((hc'.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun h : ℝ => τ * h) (𝓝[>] (0 : ℝ)) (𝓝 (τ * 0)))
  have hr := (cauchyArcRemainderOp_tendsto_zero D f).comp hr0
  have h := hc.add (hr.const_smul (cauchyArcCauchyScale σ))
  simpa only [P, Function.comp_def, cauchyArcNormalOp, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, mul_zero] using h

/-- The jump is identity on supported arc data (and is the orthogonal
support projection on the full-space realization), with orientation. -/
theorem cauchyArcNormalOp_jump (D : CauchyArcData γ v κ L) (σ : ℂ) :
    cauchyArcNormalOp D σ 1 0 - cauchyArcNormalOp D σ (-1) 0 =
      σ • cauchyArcL2Projection L := by
  let P := cauchyArcL2Projection L
  have hJ : (cauchyNormalOperator 0 σ σ : CauchyArcOp) -
      cauchyNormalOperator 0 (-σ) σ = σ • ContinuousLinearMap.id ℂ CauchyArcL2 :=
    cauchyNormalBoundary_jump σ
  have hP : P.comp P = P := cauchyArcL2Projection_idempotent L
  simp only [cauchyArcNormalOp, ← show P = cauchyArcL2Projection L from rfl, mul_zero,
    Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg]
  rw [show (P.comp ((cauchyNormalOperator 0 σ σ).comp P) +
      cauchyArcCauchyScale σ • cauchyArcRemainderOp D 0) -
      (P.comp ((cauchyNormalOperator 0 (-σ) σ).comp P) +
        cauchyArcCauchyScale σ • cauchyArcRemainderOp D 0) =
      P.comp ((cauchyNormalOperator 0 σ σ).comp P) -
        P.comp ((cauchyNormalOperator 0 (-σ) σ).comp P) by abel,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, hJ]
  simp [ContinuousLinearMap.smul_comp, hP]

/-- The average is the compressed odd flat boundary plus the exactly
normalized ordinary curved remainder at zero displacement. -/
theorem cauchyArcNormalOp_average (D : CauchyArcData γ v κ L) (σ : ℂ) :
    (1 / 2 : ℂ) • (cauchyArcNormalOp D σ 1 0 + cauchyArcNormalOp D σ (-1) 0) =
      (cauchyArcL2Projection L).comp
        ((cauchyNormalOperator 0 0 σ).comp (cauchyArcL2Projection L)) +
          cauchyArcCauchyScale σ • cauchyArcRemainderOp D 0 := by
  let P := cauchyArcL2Projection L
  have hA : (1 / 2 : ℂ) • ((cauchyNormalOperator 0 σ σ : CauchyArcOp) +
      cauchyNormalOperator 0 (-σ) σ) = cauchyNormalOperator 0 0 σ :=
    cauchyNormalBoundary_average σ
  simp only [cauchyArcNormalOp, ← show P = cauchyArcL2Projection L from rfl, mul_zero,
    Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg]
  rw [show P.comp ((cauchyNormalOperator 0 σ σ).comp P) +
      cauchyArcCauchyScale σ • cauchyArcRemainderOp D 0 +
      (P.comp ((cauchyNormalOperator 0 (-σ) σ).comp P) +
        cauchyArcCauchyScale σ • cauchyArcRemainderOp D 0) =
      (P.comp ((cauchyNormalOperator 0 σ σ).comp P) +
        P.comp ((cauchyNormalOperator 0 (-σ) σ).comp P)) +
      (cauchyArcCauchyScale σ • cauchyArcRemainderOp D 0 +
        cauchyArcCauchyScale σ • cauchyArcRemainderOp D 0) by abel,
    smul_add, ← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.add_comp,
    ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp, hA]
  module

/-- The oriented physical kernel at the normal displacement (i h v(s)).
The parameter (h) here is signed. -/
def cauchyArcPhysicalNormalKernel (γ v : ℝ → ℂ) (σ : ℂ) (h s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ * (v t / (γ t - γ s - (h : ℂ) * Complex.I * v s))

private def arcNormalFlatKernel (σ : ℂ) (h s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ * (cauchyArcNormalZ (t-s) h)⁻¹

private theorem arcNormalFlat_physical
    {h : ℝ} (hh : 0 < h) (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (f : CauchyArcL2) :
    (∀ s : ℝ, Integrable (fun t => arcNormalFlatKernel σ (τ*h) s t * f t) volume) ∧
      (cauchyNormalOperator h (σ * (τ : ℂ)) σ f : ℝ → ℂ) =ᵐ[volume] fun s =>
        ∫ t, arcNormalFlatKernel σ (τ*h) s t * f t := by
  let k : ℝ → ℂ := fun x => cauchyArcCauchyScale σ *
    (-(x : ℂ) - (↑(τ * h) : ℂ) * Complex.I)⁻¹
  have he (s t : ℝ) : k (s-t) = arcNormalFlatKernel σ (τ*h) s t := by
    have hc : -((↑(s-t)) : ℂ) = (↑(t-s) : ℂ) := by push_cast; ring
    simp only [k, arcNormalFlatKernel, cauchyArcNormalZ, hc]
  obtain ⟨hi, g, hg⟩ := cauchyNormal_full_physical hh σ τ hτ f
  refine ⟨?_, ?_⟩
  · intro s
    have his : Integrable (fun t => k (s-t) • f t) volume := hi s
    simpa only [he, smul_eq_mul] using his
  · rw [← hg]
    filter_upwards [g.coeFn_toLp] with s hs
    rw [hs, convolution_eq_swap]
    simp only [lsmul_apply, smul_eq_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun t => congrArg (fun z => z * f t) (he s t)

private theorem cauchyArcPhysicalRow
    (D : CauchyArcData γ v κ L) {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) {s : ℝ} (hs : s ∈ Icc 0 L) (f : CauchyArcL2) :
    IntegrableOn (fun t => cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t) (Icc 0 L) volume ∧
      (∫ t, arcNormalFlatKernel σ (τ*h) s t * cauchyArcL2Projection L f t) +
        cauchyArcCauchyScale σ * (∫ t, cauchyArcRemainderKernel γ v L (τ*h) (s,t) * f t) =
          ∫ t in Icc 0 L, cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t := by
  let P := cauchyArcL2Projection L
  let Kf (t : ℝ) := arcNormalFlatKernel σ (τ*h) s t * P f t
  let Kr (t : ℝ) := cauchyArcCauchyScale σ * (cauchyArcRemainderKernel γ v L (τ*h) (s,t) * f t)
  have hKf : Integrable Kf volume := (arcNormalFlat_physical hh σ τ hτ (P f)).1 s
  have hKr : Integrable Kr volume :=
    (cauchyArcRemainderKernel_integrable_mul D (τ*h) s f).const_mul _
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ s := by
    rw [ae_iff]
    simp
  have he : (fun t => Kf t + Kr t) =ᵐ[volume]
      (Icc 0 L).indicator (fun t => cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t) := by
    filter_upwards [cauchyArcL2Projection_ae L f, hn] with t hp hne
    change P f t = (Icc 0 L).indicator (⇑f) t at hp
    by_cases ht : t ∈ Icc 0 L
    · have hst : (s,t) ∈ cauchyArcSupport L := ⟨hs,ht,hne⟩
      simp only [Kf, Kr, hp, indicator_of_mem ht, cauchyArcRemainderKernel,
        indicator_of_mem hst, arcNormalFlatKernel, cauchyArcPhysicalNormalKernel,
        cauchyArcPhysicalError, one_div]
      ring
    · have hst : (s,t) ∉ cauchyArcSupport L := fun hz => ht hz.2.1
      simp only [Kf, Kr, hp, indicator_of_notMem ht, cauchyArcRemainderKernel,
        indicator_of_notMem hst, mul_zero, zero_mul, add_zero]
  refine ⟨(integrable_indicator_iff measurableSet_Icc).1
      ((integrable_congr he).1 (hKf.add hKr)), ?_⟩
  change (∫ t, Kf t) + _ = _
  rw [← integral_const_mul]
  change (∫ t, Kf t) + (∫ t, Kr t) = _
  rw [← integral_add hKf hKr, ← integral_indicator measurableSet_Icc]
  exact integral_congr_ae he

/-- The nonzero normal displacement integrals exist on each physical row,
including the interval endpoints. -/
theorem cauchyArcPhysicalNormalKernel_integrableOn
    (D : CauchyArcData γ v κ L) {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) {s : ℝ} (hs : s ∈ Icc 0 L) (f : CauchyArcL2) :
    IntegrableOn (fun t => cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t) (Icc 0 L) volume :=
  (cauchyArcPhysicalRow D hh σ τ hτ hs f).1

/-- At every positive displacement the constructed operator is the
physical curved Cauchy integral, restricted to arc data and extended by
zero. Thus its strong limits and jump are physical L² traces. -/
theorem cauchyArcNormalOp_physical (D : CauchyArcData γ v κ L) {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (f : CauchyArcL2) :
    (cauchyArcNormalOp D σ τ h f : ℝ → ℂ) =ᵐ[volume]
      (Icc 0 L).indicator (fun s => ∫ t in Icc 0 L,
        cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t) := by
  let P := cauchyArcL2Projection L
  let A := cauchyNormalOperator h (σ * (τ : ℂ)) σ (P f)
  let R := cauchyArcRemainderOp D (τ*h) f
  change ((P A + cauchyArcCauchyScale σ • R : CauchyArcL2) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (P A) (cauchyArcCauchyScale σ • R),
    Lp.coeFn_smul (cauchyArcCauchyScale σ) R, cauchyArcL2Projection_ae L A,
    (arcNormalFlat_physical hh σ τ hτ (P f)).2, cauchyArcRemainderOp_ae D (τ*h) f]
    with s hsum hsm hPa hAa hRa
  rw [hsum, Pi.add_apply, hsm, Pi.smul_apply, hPa, hRa]
  by_cases hs : s ∈ Icc 0 L
  · rw [indicator_of_mem hs, indicator_of_mem hs, hAa, smul_eq_mul]
    exact (cauchyArcPhysicalRow D hh σ τ hτ hs f).2
  · have hRs : (∫ t, cauchyArcRemainderKernel γ v L (τ*h) (s,t) * f t) = 0 := by
      have hz (t : ℝ) : (s,t) ∉ cauchyArcSupport L := fun hst => hs hst.1
      simp only [cauchyArcRemainderKernel, indicator_of_notMem (hz _), zero_mul, integral_zero]
    rw [indicator_of_notMem hs, indicator_of_notMem hs, hRs, smul_zero, add_zero]

end Nuttall.DeficitI
