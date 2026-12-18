import Nuttall.DeficitICauchyArcGeometry
import Nuttall.DeficitICauchyArcIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set
open scoped ENNReal

/-- The measured rectangle off its diagonal. -/
def cauchyArcSupport (L : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc 0 L ∧ x.2 ∈ Icc 0 L ∧ x.2 ≠ x.1}

/-- The regular, curved-minus-flat block, extended by zero. In particular
the value on the diagonal is zero. -/
def cauchyArcRemainderKernel
    (γ v : ℝ → ℂ) (L h : ℝ) (x : ℝ × ℝ) : ℂ :=
  (cauchyArcSupport L).indicator
    (fun z => cauchyArcPhysicalError γ v z.1 z.2 h) x

/-- Only use square-integrability for this difference of regular blocks. -/
def cauchyArcNormalDifference
    (γ v : ℝ → ℂ) (L h : ℝ) (x : ℝ × ℝ) : ℂ :=
  cauchyArcRemainderKernel γ v L h x -
    cauchyArcRemainderKernel γ v L 0 x

variable {γ v b : ℝ → ℂ} {κ L : ℝ}

theorem cauchyArcRemainderKernel_measurable
    (hκ : 0 ≤ κ) (hshort : κ * L ≤ 1)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1) (h : ℝ) :
    Measurable (cauchyArcRemainderKernel γ v L h) := by
  classical
  let S := cauchyArcSupport L
  have hS : MeasurableSet S := by
    have he : S = (Icc 0 L ×ˢ Icc 0 L) ∩ {x : ℝ × ℝ | x.2 = x.1}ᶜ := by
      ext x
      simp only [S, cauchyArcSupport, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_compl_iff, and_assoc]
    rw [he]
    exact (measurableSet_Icc.prod measurableSet_Icc).inter
      (isClosed_eq continuous_snd continuous_fst).measurableSet.compl
  have cg : ContinuousOn γ (Icc 0 L) :=
    fun x hx => (hγ x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc 0 L) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hfst : MapsTo Prod.fst S (Icc 0 L) := fun _ hx => hx.1
  have hsnd : MapsTo Prod.snd S (Icc 0 L) := fun _ hx => hx.2.1
  have cden : ContinuousOn
      (fun z : ℝ × ℝ => γ z.2 - γ z.1 - (h : ℂ) * Complex.I * v z.1) S :=
    ((cg.comp continuous_snd.continuousOn hsnd).sub
      (cg.comp continuous_fst.continuousOn hfst)).sub
        (continuousOn_const.mul (cv.comp continuous_fst.continuousOn hfst))
  have cZ : ContinuousOn (fun z : ℝ × ℝ => cauchyArcNormalZ (z.2 - z.1) h) S := by
    unfold cauchyArcNormalZ
    fun_prop
  have hZ (z : ℝ × ℝ) (hz : z ∈ S) : cauchyArcNormalZ (z.2 - z.1) h ≠ 0 := by
    have hu : z.2 - z.1 ≠ 0 := sub_ne_zero.mpr hz.2.2
    exact norm_pos_iff.mp
      ((abs_pos.mpr hu).trans_le (cauchyArcNormalZ_abs_le _ _))
  have hden (z : ℝ × ℝ) (hz : z ∈ S) :
      γ z.2 - γ z.1 - (h : ℂ) * Complex.I * v z.1 ≠ 0 :=
    (cauchyArcPhysicalError_bounds hκ hshort hz.1 hz.2.1 hz.2.2 hγ hv hb hunit h).1
  have hc : ContinuousOn (fun z : ℝ × ℝ => cauchyArcPhysicalError γ v z.1 z.2 h) S := by
    simpa only [cauchyArcPhysicalError, Pi.div_def, Pi.sub_def, Function.comp_def] using
      ((cv.comp continuous_snd.continuousOn hsnd).div cden hden).sub
        ((continuousOn_const (c := (1 : ℂ))).div cZ hZ)
  exact hc.measurable_piecewise continuousOn_const hS

theorem cauchyArcNormalDifference_measurable
    (hκ : 0 ≤ κ) (hshort : κ * L ≤ 1)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1) (h : ℝ) :
    Measurable (cauchyArcNormalDifference γ v L h) :=
  (cauchyArcRemainderKernel_measurable hκ hshort hγ hv hb hunit h).sub
    (cauchyArcRemainderKernel_measurable hκ hshort hγ hv hb hunit 0)

/-- Extend the verified pointwise estimate to all of the parameter plane. -/
theorem cauchyArcNormalDifference_sq_le
    (hκ : 0 ≤ κ) (hshort : κ * L ≤ 1)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1) (h : ℝ) (z : ℝ × ℝ) :
    ‖cauchyArcNormalDifference γ v L h z‖ ^ 2 ≤
      (7 * κ) ^ 2 * cauchyArcNormalMajorant h (z.2 - z.1) := by
  classical
  by_cases hz : z ∈ cauchyArcSupport L
  · have hbnd := (cauchyArcPhysicalError_bounds hκ hshort hz.1 hz.2.1 hz.2.2
        hγ hv hb hunit h).2.2.2
    simp only [cauchyArcNormalDifference, cauchyArcRemainderKernel,
      indicator_of_mem hz]
    calc
      _ ≤ (7 * κ * |h| / ‖cauchyArcNormalZ (z.2 - z.1) h‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbnd _
      _ = _ := by
        rw [div_pow, mul_pow, sq_abs, cauchyArcNormalZ_sq_norm, cauchyArcNormalMajorant]
        ring
  · simp only [cauchyArcNormalDifference, cauchyArcRemainderKernel,
      indicator_of_notMem hz, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (cauchyArcNormalMajorant_nonneg _ _)

/-- Uniform squared row bound, including zero displacement and both signs
of displacement. No bound on a singular flat kernel is used. -/
theorem cauchyArcNormalDifference_row_sq
    (hκ : 0 ≤ κ) (hshort : κ * L ≤ 1)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1) (h s : ℝ) :
    Integrable (fun t : ℝ => ‖cauchyArcNormalDifference γ v L h (s,t)‖ ^ 2) volume ∧
      (∫ t : ℝ, ‖cauchyArcNormalDifference γ v L h (s,t)‖ ^ 2) ≤
          (7 * κ) ^ 2 * (4 * |h|) := by
  have hf : Measurable
      (fun t : ℝ => ‖cauchyArcNormalDifference γ v L h (s,t)‖ ^ 2) :=
    ((cauchyArcNormalDifference_measurable hκ hshort hγ hv hb hunit h).comp
      (measurable_const.prodMk measurable_id)).norm.pow_const _
  have hg := cauchyArcNormalMajorant_integral_bound h
  have hp := measurePreserving_add_right (volume : Measure ℝ) (-s)
  have hg' : Integrable (fun t => cauchyArcNormalMajorant h (t - s)) volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (hp.integrable_comp hg.1.aestronglyMeasurable).2 hg.1
  have hmajor := hg'.const_mul ((7 * κ) ^ 2)
  have hbound := fun t => cauchyArcNormalDifference_sq_le hκ hshort hγ hv hb hunit h (s,t)
  have hInt : Integrable (fun t : ℝ => ‖cauchyArcNormalDifference γ v L h (s,t)‖ ^ 2) volume :=
    hmajor.mono' hf.aestronglyMeasurable <| ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound t
  refine ⟨hInt, (integral_mono hInt hmajor hbound).trans ?_⟩
  rw [integral_const_mul, show (∫ t, cauchyArcNormalMajorant h (t - s)) =
      (∫ u, cauchyArcNormalMajorant h u) by
    simpa only [sub_eq_add_neg] using
      hp.integral_comp (MeasurableEquiv.addRight (-s)).measurableEmbedding
        (cauchyArcNormalMajorant h)]
  exact mul_le_mul_of_nonneg_left hg.2 (sq_nonneg _)

private theorem arcLp_norm_eq_sqrt (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ = √(∫ t, ‖f t‖ ^ 2) := by
  rw [Lp.norm_def]
  change lpNorm (fun t => f t) 2 volume = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable f)]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two]

private theorem arcLp_row_cauchy_schwarz
    {K : ℝ × ℝ → ℂ} (hK : Measurable K)
    {C : ℝ} (s : ℝ)
    (hrow : Integrable (fun t : ℝ => ‖K (s,t)‖ ^ 2) volume)
    (hrowC : (∫ t, ‖K (s,t)‖ ^ 2) ≤ C)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖∫ t, K (s,t) * f t‖ ≤ √C * ‖f‖ := by
  have hr : MemLp (fun t : ℝ => K (s,t)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hrow
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure ℝ))
    Real.HolderConjugate.two_two (by simpa using hr) (by simpa using (Lp.memLp f))
  have hh' : (∫ t, ‖K (s,t)‖ * ‖f t‖) ≤
      √(∫ t, ‖K (s,t)‖ ^ 2) * √(∫ t, ‖f t‖ ^ 2) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hh
  calc
    _ ≤ (∫ t, ‖K (s,t) * f t‖) := norm_integral_le_integral_norm _
    _ = (∫ t, ‖K (s,t)‖ * ‖f t‖) := by simp only [norm_mul]
    _ ≤ _ := hh'
    _ ≤ _ := by
      rw [arcLp_norm_eq_sqrt]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrowC) (Real.sqrt_nonneg _)

/-- A finite-output-length, measured regular kernel with bounded squared
rows induces a continuous linear map on L². Its norm is at most the
square root of the squared row bound times the length of the interval. -/
theorem cauchyArc_regular_operator_of_row_sq
    {K : ℝ × ℝ → ℂ} (hK : Measurable K)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hout : ∀ s ∉ Icc 0 L, ∀ t, K (s,t) = 0)
    (hrow : ∀ s, Integrable (fun t : ℝ => ‖K (s,t)‖ ^ 2) volume ∧
      (∫ t, ‖K (s,t)‖ ^ 2) ≤ C) :
    ∃ T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ‖T‖ ≤ √(C * L) ∧
        ∀ f, (T f : ℝ → ℂ) =ᵐ[volume] fun s => ∫ t, K (s,t) * f t := by
  let V := Lp ℂ 2 (volume : Measure ℝ)
  let A (f : V) (s : ℝ) : ℂ := ∫ t, K (s,t) * f t
  have hm (f : V) : StronglyMeasurable (A f) :=
    (hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
      |>.integral_prod_right'
  have hf0 (f : V) (s : ℝ) (hs : s ∉ Icc 0 L) : A f s = 0 := by
    simp [A, hout s hs]
  have hpt (f : V) (s : ℝ) : ‖A f s‖ ≤ √C * ‖f‖ :=
    arcLp_row_cauchy_schwarz hK s (hrow s).1 (hrow s).2 f
  let B (f : V) : ℝ → ℝ :=
    (Icc 0 L).indicator (fun _ => C * ‖f‖ ^ 2)
  have hB (f : V) : Integrable (B f) volume := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hBi (f : V) : (∫ s, B f s) = C * ‖f‖ ^ 2 * L := by
    simp only [B, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le hL, sub_zero, smul_eq_mul]
    ring
  have hdom (f : V) (s : ℝ) : ‖A f s‖ ^ 2 ≤ B f s := by
    by_cases hs : s ∈ Icc 0 L
    · simp only [B, indicator_of_mem hs]
      calc
        _ ≤ (√C * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpt f s) _
        _ = _ := by rw [mul_pow, Real.sq_sqrt hC]
    · simp [B, indicator_of_notMem hs, hf0 f s hs]
  have hAsq (f : V) : Integrable (fun s => ‖A f s‖ ^ 2) volume := by
    refine (hB f).mono' ((hm f).measurable.norm.pow_const 2).aestronglyMeasurable ?_
    exact ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom f s
  have hAlp (f : V) : MemLp (A f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hm f).aestronglyMeasurable).2 (hAsq f)
  have hrLp (s : ℝ) : MemLp (fun t : ℝ => K (s,t)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 (hrow s).1
  have hprod (f : V) (s : ℝ) : Integrable (fun t => K (s,t) * f t) volume :=
    (hrLp s).integrable_mul (Lp.memLp f)
  let F (f : V) : V := (hAlp f).toLp (A f)
  have hF (f : V) : (F f : ℝ → ℂ) =ᵐ[volume] A f := (hAlp f).coeFn_toLp
  let M : V →ₗ[ℂ] V :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hF (f + g), hF f, hF g, Lp.coeFn_add (F f) (F g)]
          with s hs hsf hsg hsum
        change F (f + g) s = (F f + F g) s
        rw [hs, hsum]
        change A (f + g) s = F f s + F g s
        rw [hsf, hsg]
        change (∫ t, K (s,t) * (f + g) t) =
          (∫ t, K (s,t) * f t) + (∫ t, K (s,t) * g t)
        rw [← integral_add (hprod f s) (hprod g s)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with t ht
        change (f + g) t = f t + g t at ht
        rw [ht, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f)] with s hs hsf hsm
        change F (c • f) s = (c • F f) s
        rw [hs, hsm]
        change A (c • f) s = c * F f s
        rw [hsf]
        change (∫ t, K (s,t) * (c • f) t) = c * (∫ t, K (s,t) * f t)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with t ht
        change (c • f) t = c * f t at ht
        rw [ht]
        ring }
  have hnorm (f : V) : ‖M f‖ ≤ √(C * L) * ‖f‖ := by
    change ‖F f‖ ≤ _
    rw [arcLp_norm_eq_sqrt]
    have hI : (∫ s, ‖F f s‖ ^ 2) = ∫ s, ‖A f s‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hF f] with s hs
      rw [hs]
    rw [hI]
    calc
      _ ≤ √(∫ s, B f s) :=
        Real.sqrt_le_sqrt (integral_mono (hAsq f) (hB f) (hdom f))
      _ = _ := by
        rw [hBi, show C * ‖f‖ ^ 2 * L = (C * L) * ‖f‖ ^ 2 by ring,
          Real.sqrt_mul (mul_nonneg hC hL), Real.sqrt_sq (norm_nonneg _)]
  exact ⟨M.mkContinuous _ hnorm, M.mkContinuous_norm_le (Real.sqrt_nonneg _) hnorm, hF⟩

/-- Operator norm for the normal-displacement correction on a short arc,
with the already subtracted flat kernel and exact zero extension. -/
theorem cauchyArcNormalDifference_operator
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hshort : κ * L ≤ 1)
    (hγ : ∀ x ∈ Icc 0 L, HasDerivAt γ (v x) x)
    (hv : ∀ x ∈ Icc 0 L, HasDerivAt v (b x) x)
    (hb : ∀ x ∈ Icc 0 L, ‖b x‖ ≤ κ)
    (hunit : ∀ x ∈ Icc 0 L, ‖v x‖ = 1) (h : ℝ) :
    ∃ T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ‖T‖ ≤ 14 * κ * √(L * |h|) ∧
        ∀ f, (T f : ℝ → ℂ) =ᵐ[volume] fun s =>
          ∫ t, cauchyArcNormalDifference γ v L h (s,t) * f t := by
  have hK := cauchyArcNormalDifference_measurable hκ hshort hγ hv hb hunit h
  have hr := cauchyArcNormalDifference_row_sq hκ hshort hγ hv hb hunit h
  have hout (s : ℝ) (hs : s ∉ Icc 0 L) (t : ℝ) :
      cauchyArcNormalDifference γ v L h (s,t) = 0 := by
    have hz : (s,t) ∉ cauchyArcSupport L := fun ht => hs ht.1
    simp [cauchyArcNormalDifference, cauchyArcRemainderKernel, hz]
  obtain ⟨T, hbound, hT⟩ := cauchyArc_regular_operator_of_row_sq hK (by positivity) hL hout hr
  refine ⟨T, hbound.trans_eq ?_, hT⟩
  rw [show (7 * κ) ^ 2 * (4 * |h|) * L =
    (14 * κ) ^ 2 * (L * |h|) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ 14 * κ)]

end Nuttall.DeficitI
