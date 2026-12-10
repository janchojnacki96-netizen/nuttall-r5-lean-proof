import Nuttall.DeficitICauchyBlockBounds
import Nuttall.DeficitICauchyArcNormalTraces
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set Filter
open scoped ENNReal

/-- An absolutely measured kernel whose weighted row and column masses
are both bounded by the same multiple of the corresponding Schur weight. -/
structure CauchyWeightedSchurData (μ : Measure ℝ) (K : ℝ × ℝ → ℂ) (p : ℝ → ℝ)
    (C : ℝ) : Prop where
  kernel_measurable : Measurable K
  weight_measurable : Measurable p
  weight_nonneg : ∀ t, 0 ≤ p t
  weight_pos : ∀ᵐ t ∂μ, 0 < p t
  bound_nonneg : 0 ≤ C
  row : ∀ᵐ s ∂μ, Integrable (fun t => ‖K (s,t)‖ * p t) μ ∧
    (∫ t, ‖K (s,t)‖ * p t ∂μ) ≤ C * p s
  col : ∀ᵐ t ∂μ, Integrable (fun s => ‖K (s,t)‖ * p s) μ ∧
    (∫ s, ‖K (s,t)‖ * p s ∂μ) ≤ C * p t

private theorem schurLp_norm_eq_sqrt {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖ = √(∫ t, ‖f t‖ ^ 2 ∂μ) := by
  rw [Lp.norm_def]
  change lpNorm (fun t => f t) 2 μ = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable f)]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two]

private theorem weightedSchur_sqrt_memLp {μ : Measure ℝ}
    {a : ℝ → ℝ} (ha : Measurable a) (ha0 : ∀ t, 0 ≤ a t) (hInt : Integrable a μ) :
    MemLp (fun t => √(a t)) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (ha.sqrt.aestronglyMeasurable)).2 ?_
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ha0 _)] using hInt

private theorem weightedSchur_sqrt_product {k f ps pt : ℝ}
    (hk : 0 ≤ k) (hf : 0 ≤ f) (hs : 0 < ps) (ht : 0 < pt) :
    √(k * pt / ps) * √(k * ps / pt * f^2) = k*f := by
  have ha : 0 ≤ k * pt / ps := by positivity
  rw [← Real.sqrt_mul ha,
    show (k * pt / ps) * (k * ps / pt * f^2) = (k*f)^2 by
      field_simp [hs.ne', ht.ne'],
    Real.sqrt_sq (mul_nonneg hk hf)]

private theorem weightedSchur_col_mul [SFinite μ]
    {K : ℝ × ℝ → ℂ} {p : ℝ → ℝ} {C : ℝ}
    (D : CauchyWeightedSchurData μ K p C) (f : Lp ℂ 2 μ) :
    let b : ℝ × ℝ → ℝ := fun z => ‖K z‖ * p z.1 / p z.2 * ‖f z.2‖ ^ 2
    Integrable b (μ.prod μ) ∧
      (∫ s, ∫ t, b (s,t) ∂μ ∂μ) ≤ C * ∫ t, ‖f t‖ ^ 2 ∂μ := by
  intro b
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hbm : Measurable b := by
    exact (((D.kernel_measurable.norm.mul (D.weight_measurable.comp measurable_fst)).div
      (D.weight_measurable.comp measurable_snd)).mul
      (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).norm.pow_const _))
  have hb0 (z : ℝ × ℝ) : 0 ≤ b z :=
    mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) (D.weight_nonneg _))
      (D.weight_nonneg _)) (sq_nonneg _)
  have hcol : ∀ᵐ t ∂μ, Integrable (fun s => b (s,t)) μ ∧
        (∫ s, b (s,t) ∂μ) ≤ C * ‖f t‖ ^ 2 := by
    filter_upwards [D.col, D.weight_pos] with t ht ht0
    have hc : (fun s => b (s,t)) =
        fun s => (‖f t‖ ^ 2 / p t) * (‖K (s,t)‖ * p s) := by
      ext s
      dsimp only [b]
      ring
    rw [hc]
    refine ⟨ht.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc
      _ ≤ (‖f t‖ ^ 2 / p t) * (C * p t) :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = _ := by field_simp [ht0.ne']
  have houter : Integrable (fun t => ∫ s, b (s,t) ∂μ) μ := by
    refine (hf.const_mul C).mono' hbm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hcol] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun s => hb0 (s,t)))]
    exact ht.2
  have hB : Integrable b (μ.prod μ) :=
    (integrable_prod_iff' hbm.aestronglyMeasurable).2 ⟨hcol.mono fun _ h => h.1, by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hb0 _)] using houter⟩
  refine ⟨hB, ?_⟩
  rw [← integral_prod b hB, integral_prod_symm b hB, ← integral_const_mul]
  exact integral_mono_ae houter (hf.const_mul C) (hcol.mono fun _ h => h.2)

private theorem weightedSchur_sq_pointwise [SFinite μ]
    {K : ℝ × ℝ → ℂ} {p : ℝ → ℝ} {C : ℝ}
    (D : CauchyWeightedSchurData μ K p C) (f : Lp ℂ 2 μ) :
    let b : ℝ × ℝ → ℝ := fun z => ‖K z‖ * p z.1 / p z.2 * ‖f z.2‖ ^ 2
    ∀ᵐ s ∂μ, Integrable (fun t => K (s,t) * f t) μ ∧
      ‖∫ t, K (s,t) * f t ∂μ‖ ^ 2 ≤ C * (∫ t, b (s,t) ∂μ) := by
  intro b
  have hB := (weightedSchur_col_mul D f).1
  filter_upwards [hB.prod_right_ae, D.row, D.weight_pos] with s hBs hRs hs
  let a : ℝ → ℝ := fun t => ‖K (s,t)‖ * p t / p s
  have ha : Integrable a μ := hRs.1.div_const _
  have ha_bound : (∫ t, a t ∂μ) ≤ C := by
    change (∫ t, (‖K (s,t)‖ * p t) / p s ∂μ) ≤ C
    rw [integral_div]
    exact (div_le_iff₀ hs).2 hRs.2
  have hKm : Measurable (fun t => K (s,t)) :=
    D.kernel_measurable.comp (measurable_const.prodMk measurable_id)
  have ham : Measurable a := (hKm.norm.mul D.weight_measurable).div_const _
  have hbsm : Measurable (fun t => b (s,t)) :=
    (((hKm.norm.mul (measurable_const (a := p s))).div D.weight_measurable).mul
      ((Lp.stronglyMeasurable f).measurable.norm.pow_const _))
  have ha0 (t : ℝ) : 0 ≤ a t :=
    div_nonneg (mul_nonneg (norm_nonneg _) (D.weight_nonneg _)) hs.le
  have hb0 (t : ℝ) : 0 ≤ b (s,t) :=
    mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg _) hs.le) (D.weight_nonneg _)) (sq_nonneg _)
  have hAa := weightedSchur_sqrt_memLp ham ha0 ha
  have hBb := weightedSchur_sqrt_memLp hbsm hb0 hBs
  have hpoint : (fun t => √(a t) * √(b (s,t))) =ᵐ[μ] fun t => ‖K (s,t) * f t‖ := by
    filter_upwards [D.weight_pos] with t ht
    rw [norm_mul]
    exact weightedSchur_sqrt_product (norm_nonneg _) (norm_nonneg _) hs ht
  have hI : Integrable (fun t => K (s,t) * f t) μ :=
    integrable_norm_iff ((hKm.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable) |>.1
      ((integrable_congr hpoint).1 (hAa.integrable_mul hBb))
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (f := fun t => √(a t)) (g := fun t => √(b (s,t)))
    (by simpa using hAa) (by simpa using hBb)
  simp only [Real.rpow_two, Real.sq_sqrt (ha0 _), Real.sq_sqrt (hb0 _), ← Real.sqrt_eq_rpow] at hholder
  refine ⟨hI, ?_⟩
  have hbnd :
      ‖∫ t, K (s,t) * f t ∂μ‖ ≤ √C * √(∫ t, b (s,t) ∂μ) := calc
    _ ≤ (∫ t, ‖K (s,t) * f t‖ ∂μ) := norm_integral_le_integral_norm _
    _ = _ := (integral_congr_ae hpoint).symm
    _ ≤ _ := hholder
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha_bound) (Real.sqrt_nonneg _)
  calc
    _ ≤ (√C * √(∫ t, b (s,t) ∂μ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbnd _
    _ = _ := by rw [mul_pow, Real.sq_sqrt D.bound_nonneg, Real.sq_sqrt (integral_nonneg hb0)]

/-- Weighted Schur test on a possibly infinite measured domain. The proof
uses the product integral of the weighted input energy, not square
integrability of the kernel on the product domain. -/
theorem cauchyWeightedSchur_operator {μ : Measure ℝ} [SFinite μ]
    {K : ℝ × ℝ → ℂ} {p : ℝ → ℝ} {C : ℝ}
    (D : CauchyWeightedSchurData μ K p C) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ‖T‖ ≤ C ∧
      ∀ f, (∀ᵐ s ∂μ, Integrable (fun t => K (s,t) * f t) μ) ∧
        (T f : ℝ → ℂ) =ᵐ[μ] fun s => ∫ t, K (s,t) * f t ∂μ := by
  let V := Lp ℂ 2 μ
  let A (f : V) (s : ℝ) : ℂ := ∫ t, K (s,t) * f t ∂μ
  let B (f : V) (z : ℝ × ℝ) : ℝ := ‖K z‖ * p z.1 / p z.2 * ‖f z.2‖ ^ 2
  have hm (f : V) : StronglyMeasurable (A f) :=
    (D.kernel_measurable.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  have hB (f : V) : Integrable (B f) (μ.prod μ) := (weightedSchur_col_mul D f).1
  have hh (f : V) : ∀ᵐ s ∂μ,
      Integrable (fun t => K (s,t) * f t) μ ∧ ‖A f s‖ ^ 2 ≤ C * (∫ t, B f (s,t) ∂μ) :=
    weightedSchur_sq_pointwise D f
  have hCB (f : V) : Integrable (fun s => C * ∫ t, B f (s,t) ∂μ) μ :=
    (hB f).integral_prod_left.const_mul C
  have hAsq (f : V) : Integrable (fun s => ‖A f s‖ ^ 2) μ := by
    refine (hCB f).mono' ((hm f).measurable.norm.pow_const _).aestronglyMeasurable ?_
    exact (hh f).mono fun _ hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hs.2
  have hAlp (f : V) : MemLp (A f) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hm f).aestronglyMeasurable).2 (hAsq f)
  let F (f : V) : V := (hAlp f).toLp (A f)
  have hF (f : V) : (F f : ℝ → ℂ) =ᵐ[μ] A f := (hAlp f).coeFn_toLp
  let M : V →ₗ[ℂ] V :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hF (f+g), hF f, hF g, Lp.coeFn_add (F f) (F g), hh f, hh g]
          with s hs hsf hsg hsum hfi hgi
        change F (f+g) s = (F f + F g) s
        rw [hs, hsum]
        change A (f+g) s = F f s + F g s
        rw [hsf, hsg]
        change (∫ t, K (s,t) * (f+g) t ∂μ) =
          (∫ t, K (s,t) * f t ∂μ) + (∫ t, K (s,t) * g t ∂μ)
        rw [← integral_add hfi.1 hgi.1]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with t ht
        change (f+g) t = f t + g t at ht
        rw [ht, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f)] with s hs hsf hsm
        change F (c • f) s = (c • F f) s
        rw [hs, hsm]
        change A (c • f) s = c * F f s
        rw [hsf]
        change (∫ t, K (s,t) * (c • f) t ∂μ) = c * (∫ t, K (s,t) * f t ∂μ)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with t ht
        change (c • f) t = c * f t at ht
        rw [ht]
        ring }
  have hnorm (f : V) : ‖M f‖ ≤ C * ‖f‖ := by
    change ‖F f‖ ≤ _
    rw [schurLp_norm_eq_sqrt (F f)]
    have hI : (∫ s, ‖F f s‖ ^ 2 ∂μ) = ∫ s, ‖A f s‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF f] with s hs
      rw [hs]
    rw [hI, schurLp_norm_eq_sqrt f]
    calc
      _ ≤ √(∫ s, C * (∫ t, B f (s,t) ∂μ) ∂μ) :=
        Real.sqrt_le_sqrt (integral_mono_ae (hAsq f) (hCB f) ((hh f).mono fun _ h => h.2))
      _ = √(C * (∫ s, ∫ t, B f (s,t) ∂μ ∂μ)) := by rw [integral_const_mul]
      _ ≤ √(C ^ 2 * (∫ t, ‖f t‖ ^ 2 ∂μ)) := by
        apply Real.sqrt_le_sqrt
        rw [pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (weightedSchur_col_mul D f).2 D.bound_nonneg
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq D.bound_nonneg]
  exact ⟨M.mkContinuous _ hnorm, M.mkContinuous_norm_le D.bound_nonneg hnorm,
    fun f => ⟨(hh f).mono fun _ h => h.1, hF f⟩⟩

/-- Lebesgue length in the positive ray parameter. Endpoints themselves
do not contribute to any of these L² spaces or integrals. -/
def cauchyRayMeasure : Measure ℝ := volume.restrict (Ioi 0)

def cauchyRayWeight (s : ℝ) : ℝ := (√s)⁻¹

/-- Upper and lower rays in local coordinates; z₀ and ω permit a common
rigid motion, including a rotation to horizontal directions. -/
def cauchyUpperRay (z₀ ω : ℂ) (a b s : ℝ) : ℂ :=
  z₀ + ω * (⟨a, b+s⟩ : ℂ)

def cauchyLowerRay (z₀ ω : ℂ) (a b s : ℝ) : ℂ :=
  z₀ + ω * (⟨a, -b-s⟩ : ℂ)

/-- Inter-ray Cauchy kernel with tangent in the source variable. True maps
the lower ray to the upper; false maps the upper ray to the lower. The
unit factor σ can adjust the orientation of the source ray. -/
def cauchyOppositeRaysKernel (z₀ ω σ : ℂ) (a b : ℝ) (upperTarget : Bool)
    (x : ℝ × ℝ) : ℂ :=
  if upperTarget then
    cauchyArcCauchyScale σ *
      ((-(ω * Complex.I)) / (cauchyLowerRay z₀ ω a b x.2 - cauchyUpperRay z₀ ω a b x.1))
  else
    cauchyArcCauchyScale σ *
      ((ω * Complex.I) / (cauchyUpperRay z₀ ω a b x.2 - cauchyLowerRay z₀ ω a b x.1))

theorem cauchyOppositeRaysKernel_measurable (z₀ ω σ : ℂ) (a b : ℝ) (upperTarget : Bool) :
    Measurable (cauchyOppositeRaysKernel z₀ ω σ a b upperTarget) := by
  have hc (y : ℝ) : (⟨a,y⟩ : ℂ) = (a : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hu : Continuous (cauchyUpperRay z₀ ω a b) := by
    change Continuous (fun s : ℝ => z₀ + ω * (⟨a,b+s⟩ : ℂ))
    simp only [hc]
    fun_prop
  have hl : Continuous (cauchyLowerRay z₀ ω a b) := by
    change Continuous (fun s : ℝ => z₀ + ω * (⟨a,-b-s⟩ : ℂ))
    simp only [hc]
    fun_prop
  cases upperTarget
  · exact measurable_const.mul (measurable_const.div
      ((hu.measurable.comp measurable_snd).sub (hl.measurable.comp measurable_fst)))
  · exact measurable_const.mul (measurable_const.div
      ((hl.measurable.comp measurable_snd).sub (hu.measurable.comp measurable_fst)))

private theorem cauchyRay_rotated_inv_norm_le
    {z₀ ω : ℂ} (hω : ‖ω‖ = 1) {a b s t : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t) :
    ‖cauchyUpperRay z₀ ω a b s - cauchyLowerRay z₀ ω a b t‖⁻¹ ≤ (s+t)⁻¹ := by
  rw [cauchyUpperRay, cauchyLowerRay,
    show z₀ + ω * (⟨a,b+s⟩ : ℂ) - (z₀ + ω * (⟨a,-b-t⟩ : ℂ)) =
        ω * ((⟨a,b+s⟩ : ℂ) - (⟨a,-b-t⟩ : ℂ)) by ring,
    norm_mul, hω, one_mul]
  exact oppositeRays_inv_dist_le hb hs ht

private theorem cauchyArcCauchyScale_abs {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ‖cauchyArcCauchyScale σ‖ = (2 * Real.pi)⁻¹ := by
  rw [cauchyArcCauchyScale, norm_div, hσ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), one_div]

theorem cauchyOppositeRaysKernel_norm_le
    {z₀ ω σ : ℂ} (hω : ‖ω‖ = 1) (hσ : ‖σ‖ = 1)
    {a b s t : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t) (upperTarget : Bool) :
    ‖cauchyOppositeRaysKernel z₀ ω σ a b upperTarget (s,t)‖ ≤
      (2 * Real.pi)⁻¹ * (s+t)⁻¹ := by
  cases upperTarget
  · simp only [cauchyOppositeRaysKernel, Bool.false_eq_true, ite_false, norm_mul, norm_div,
      hω, Complex.norm_I, mul_one, one_div, cauchyArcCauchyScale_abs hσ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_comm]
    exact cauchyRay_rotated_inv_norm_le hω hb ht hs
  · simp only [cauchyOppositeRaysKernel, ite_true, norm_mul, norm_div,
      norm_neg, hω, Complex.norm_I, mul_one, one_div, cauchyArcCauchyScale_abs hσ]
    rw [norm_sub_rev (cauchyLowerRay z₀ ω a b t) (cauchyUpperRay z₀ ω a b s)]
    exact mul_le_mul_of_nonneg_left
      (cauchyRay_rotated_inv_norm_le (z₀ := z₀) (a := a) hω hb hs ht)
      (inv_nonneg.mpr (mul_nonneg (by norm_num) Real.pi_pos.le))

private theorem cauchyRay_weighted_integral (s : ℝ) (hs : 0 < s) :
    Integrable (fun t => (2 * Real.pi)⁻¹ * (s+t)⁻¹ * cauchyRayWeight t) cauchyRayMeasure ∧
      (∫ t, (2 * Real.pi)⁻¹ * (s+t)⁻¹ * cauchyRayWeight t ∂cauchyRayMeasure) =
        (1 / 2 : ℝ) * cauchyRayWeight s := by
  have hI : (∫ t, (√t)⁻¹ / (s+t) ∂cauchyRayMeasure) = Real.pi * (√s)⁻¹ :=
    integral_touchingSchurWeight hs
  have h0 : 0 < Real.pi * (√s)⁻¹ := by positivity
  have hInt : Integrable (fun t => (√t)⁻¹ / (s+t)) cauchyRayMeasure := by
    by_contra hn
    rw [integral_undef hn] at hI
    exact h0.ne' hI.symm
  have he : (fun t => (2 * Real.pi)⁻¹ * (s+t)⁻¹ * cauchyRayWeight t) =
       fun t => (2 * Real.pi)⁻¹ * ((√t)⁻¹ / (s+t)) := by
    ext t
    rw [cauchyRayWeight, div_eq_mul_inv]
    ring
  rw [he]
  refine ⟨hInt.const_mul _, ?_⟩
  rw [integral_const_mul, hI, cauchyRayWeight]
  field_simp [Real.pi_ne_zero]

/-- Both orders of the Schur test use the exact same π weight integral.
The normalized row and column majorants therefore have mass one half. -/
theorem cauchyOppositeRays_schurData
    {z₀ ω σ : ℂ} (hω : ‖ω‖ = 1) (hσ : ‖σ‖ = 1)
    {a b : ℝ} (hb : 0 ≤ b) (upperTarget : Bool) :
    CauchyWeightedSchurData cauchyRayMeasure
      (cauchyOppositeRaysKernel z₀ ω σ a b upperTarget) cauchyRayWeight (1/2) := by
  let K := cauchyOppositeRaysKernel z₀ ω σ a b upperTarget
  let p := cauchyRayWeight
  have hK : Measurable K := cauchyOppositeRaysKernel_measurable z₀ ω σ a b upperTarget
  have hp : Measurable p := Real.continuous_sqrt.measurable.inv
  have hp0 (s : ℝ) : 0 ≤ p s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpos : ∀ᵐ s ∂cauchyRayMeasure, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hp' : ∀ᵐ s ∂cauchyRayMeasure, 0 < p s := by
    filter_upwards [hpos] with s hs
    exact inv_pos.mpr (Real.sqrt_pos.mpr hs)
  refine ⟨hK, hp, hp0, hp', by norm_num, ?_, ?_⟩
  · filter_upwards [hpos] with s hs
    obtain ⟨hB, hBI⟩ := cauchyRay_weighted_integral s hs
    have hh : ∀ᵐ t ∂cauchyRayMeasure,
        ‖K (s,t)‖ * p t ≤ (2 * Real.pi)⁻¹ * (s+t)⁻¹ * p t := by
      filter_upwards [hpos] with t ht
      exact mul_le_mul_of_nonneg_right
        (cauchyOppositeRaysKernel_norm_le hω hσ hb hs ht upperTarget) (hp0 t)
    have hme : Measurable (fun t => ‖K (s,t)‖ * p t) :=
      (hK.comp (measurable_const.prodMk measurable_id)).norm.mul hp
    have hI : Integrable (fun t => ‖K (s,t)‖ * p t) cauchyRayMeasure := by
      refine hB.mono' hme.aestronglyMeasurable ?_
      exact hh.mono fun t ht => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hp0 t))]
    exact ⟨hI, (integral_mono_ae hI hB hh).trans_eq hBI⟩
  · filter_upwards [hpos] with t ht
    obtain ⟨hB, hBI⟩ := cauchyRay_weighted_integral t ht
    have hh : ∀ᵐ s ∂cauchyRayMeasure,
        ‖K (s,t)‖ * p s ≤ (2 * Real.pi)⁻¹ * (t+s)⁻¹ * p s := by
      filter_upwards [hpos] with s hs
      rw [add_comm t s]
      exact mul_le_mul_of_nonneg_right
        (cauchyOppositeRaysKernel_norm_le hω hσ hb hs ht upperTarget) (hp0 s)
    have hme : Measurable (fun s => ‖K (s,t)‖ * p s) :=
      (hK.comp (measurable_id.prodMk measurable_const)).norm.mul hp
    have hI : Integrable (fun s => ‖K (s,t)‖ * p s) cauchyRayMeasure := by
      refine hB.mono' hme.aestronglyMeasurable ?_
      exact hh.mono fun s hs => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hp0 s))]
    exact ⟨hI, (integral_mono_ae hI hB hh).trans_eq hBI⟩

/-- Actual cross-ray Cauchy integral on L², in either order. The estimate
is independent of the endpoint gap and uses no Hilbert–Schmidt comparison. -/
theorem cauchyOppositeRays_operator
    {z₀ ω σ : ℂ} (hω : ‖ω‖ = 1) (hσ : ‖σ‖ = 1)
    {a b : ℝ} (hb : 0 ≤ b) (upperTarget : Bool) :
    ∃ T : Lp ℂ 2 cauchyRayMeasure →L[ℂ] Lp ℂ 2 cauchyRayMeasure, ‖T‖ ≤ 1/2 ∧
      ∀ f, (∀ᵐ s ∂cauchyRayMeasure, Integrable (fun t =>
        cauchyOppositeRaysKernel z₀ ω σ a b upperTarget (s,t) * f t) cauchyRayMeasure) ∧
        (T f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] fun s =>
          ∫ t, cauchyOppositeRaysKernel z₀ ω σ a b upperTarget (s,t) * f t ∂cauchyRayMeasure := by
  let _ : SFinite cauchyRayMeasure := by
    unfold cauchyRayMeasure
    infer_instance
  exact cauchyWeightedSchur_operator (cauchyOppositeRays_schurData hω hσ hb upperTarget)

end Nuttall.DeficitI
