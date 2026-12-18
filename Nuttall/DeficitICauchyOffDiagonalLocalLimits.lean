import Nuttall.DeficitICauchyTouchingArcOperator

/-!
# Local physical boundary limits of touching off-diagonal Cauchy blocks

A fixed normal displacement can intersect a touching arc. We only construct
bounded displaced operators after trimming the target away from the touching
vertex and taking displacement small relative to the trim. The undisplaced
full block is the previously verified weighted-Schur operator.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Nuttall.DeficitI

/-- Target parameter at least ε from its touching endpoint; source arclength
and target arclength are measured away from the common endpoint. -/
def cauchyTouchingTrimSupport (ε L M : ℝ) : Set (ℝ × ℝ) :=
  (Ioc 0 L ∩ Ici ε) ×ˢ Ioc 0 M

def cauchyTouchingTrimKernel (γ η n w : ℝ → ℂ) (σ : ℂ) (ε L M h : ℝ)
    (z : ℝ × ℝ) : ℂ :=
  (cauchyTouchingTrimSupport ε L M).indicator
    (fun z => cauchyArcCauchyScale σ * (w z.2 / (η z.2 - γ z.1 - (h : ℂ) * n z.1))) z

theorem cauchyTouchingTrimKernel_zero_trim_zero (γ η n w : ℝ → ℂ) (σ : ℂ) (L M : ℝ) :
    cauchyTouchingTrimKernel γ η n w σ 0 L M 0 = cauchyTouchingArcKernel γ η w σ L M := by
  have he : cauchyTouchingTrimSupport 0 L M = Ioc 0 L ×ˢ Ioc 0 M := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.1, hz.2⟩
    · exact fun hz => ⟨⟨hz.1, hz.1.1.le⟩, hz.2⟩
  funext z
  simp only [cauchyTouchingTrimKernel, cauchyTouchingArcKernel, he, Complex.ofReal_zero, zero_mul, sub_zero]

theorem cauchyTouchingTrimKernel_measurable
    {γ η v n w : ℝ → ℂ} {L M : ℝ} (A : CauchyFiniteArcData γ v L)
    (B : CauchyFiniteArcData η w M) (hn : ContinuousOn n (Icc 0 L))
    (σ : ℂ) (ε h : ℝ) : Measurable (cauchyTouchingTrimKernel γ η n w σ ε L M h) := by
  classical
  let γ' := (Icc 0 L).piecewise γ (fun _ => 0)
  let η' := (Icc 0 M).piecewise η (fun _ => 0)
  let n' := (Icc 0 L).piecewise n (fun _ => 0)
  let w' := (Icc 0 M).piecewise w (fun _ => 0)
  have hγ : Measurable γ' :=
    A.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hη : Measurable η' :=
    B.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hn' : Measurable n' := hn.measurable_piecewise continuousOn_const measurableSet_Icc
  have hw : Measurable w' :=
    B.tangent_continuous.measurable_piecewise continuousOn_const measurableSet_Icc
  have hm : MeasurableSet (cauchyTouchingTrimSupport ε L M) :=
    (measurableSet_Ioc.inter measurableSet_Ici).prod measurableSet_Ioc
  have hden : Measurable (fun z : ℝ × ℝ => η' z.2 - γ' z.1 - (h : ℂ) * n' z.1) :=
    ((hη.comp measurable_snd).sub (hγ.comp measurable_fst)).sub
      (measurable_const.mul (hn'.comp measurable_fst))
  have hk := (measurable_const (a := cauchyArcCauchyScale σ)).mul
    ((hw.comp measurable_snd).div hden)
  have he : cauchyTouchingTrimKernel γ η n w σ ε L M h =
      (cauchyTouchingTrimSupport ε L M).indicator
        (fun z => cauchyArcCauchyScale σ * (w' z.2 / (η' z.2 - γ' z.1 - (h : ℂ) * n' z.1))) := by
    funext z
    unfold cauchyTouchingTrimKernel
    by_cases hz : z ∈ cauchyTouchingTrimSupport ε L M
    · have hs : z.1 ∈ Icc 0 L := ⟨hz.1.1.1.le, hz.1.1.2⟩
      have ht : z.2 ∈ Icc 0 M := ⟨hz.2.1.le, hz.2.2⟩
      rw [indicator_of_mem hz, indicator_of_mem hz]
      simp only [γ', η', n', w', piecewise_eq_of_mem _ _ _ hs, piecewise_eq_of_mem _ _ _ ht]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [he]
  exact hk.indicator hm

private theorem cauchyTouching_displaced_denom {c ε h s t : ℝ} {a n : ℂ}
    (hc : 0 < c) (hε : 0 < ε) (hs : ε ≤ s) (ht : 0 ≤ t)
    (hsep : c * (s+t) ≤ ‖a‖) (hn : ‖n‖ ≤ 1) (hh : |h| ≤ c*ε/2) :
    0 < ‖a‖ ∧ ‖(h : ℂ) * n‖ ≤ |h| ∧ ‖a‖ / 2 ≤ ‖a - (h : ℂ) * n‖ := by
  have hm : ‖(h : ℂ) * n‖ ≤ |h| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (abs_nonneg h)
  have hs' : c*ε ≤ c*(s+t) := mul_le_mul_of_nonneg_left (by linarith) hc.le
  have hd := norm_sub_norm_le a (a - (h : ℂ) * n)
  rw [show a - (a - (h : ℂ) * n) = (h : ℂ) * n by ring] at hd
  refine ⟨(mul_pos hc hε).trans_le (hs'.trans hsep), hm, ?_⟩
  linarith

/-- All estimates are relative to the *actual* undisplaced kernel, enabling
reuse of the identical weighted row and column masses from the touching
block. The second bound uses zero displacement on the same trimmed target. -/
theorem cauchyTouchingTrimKernel_bounds
    {γ η n w : ℝ → ℂ} {σ : ℂ} {L M c ε h : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖)
    (hn : ∀ s ∈ Icc 0 L, ‖n s‖ ≤ 1) (hh : |h| ≤ c*ε/2) (z : ℝ × ℝ) :
    ‖cauchyTouchingTrimKernel γ η n w σ ε L M h z‖ ≤
      2 * ‖cauchyTouchingArcKernel γ η w σ L M z‖ ∧
    ‖cauchyTouchingTrimKernel γ η n w σ ε L M h z -
      cauchyTouchingTrimKernel γ η n w σ ε L M 0 z‖ ≤
      (2*|h|/(c*ε)) * ‖cauchyTouchingArcKernel γ η w σ L M z‖ := by
  by_cases hz : z ∈ cauchyTouchingTrimSupport ε L M
  · have hz' : z ∈ Ioc 0 L ×ˢ Ioc 0 M := ⟨hz.1.1, hz.2⟩
    let a := η z.2 - γ z.1
    let b := (h : ℂ) * n z.1
    let W := cauchyArcCauchyScale σ * w z.2
    have hag : c * (z.1+z.2) ≤ ‖a‖ := by
      rw [show ‖a‖ = ‖γ z.1 - η z.2‖ from norm_sub_rev _ _]
      exact hsep _ hz'.1 _ hz'.2
    have hcε : 0 < c*ε := mul_pos hc hε
    have hse : ε ≤ z.1 := hz.1.2
    have hεa : c*ε ≤ ‖a‖ := (mul_le_mul_of_nonneg_left
      (hse.trans (le_add_of_nonneg_right hz'.2.1.le)) hc.le).trans hag
    obtain ⟨ha, hb, hd⟩ := cauchyTouching_displaced_denom hc hε hz.1.2 hz.2.1.le hag
      (hn _ ⟨hz'.1.1.le, hz'.1.2⟩) hh
    have had : 0 < ‖a-b‖ := (half_pos ha).trans_le hd
    have ha' := norm_pos_iff.mp ha
    have had' := norm_pos_iff.mp had
    simp only [cauchyTouchingTrimKernel, cauchyTouchingArcKernel, indicator_of_mem hz,
      indicator_of_mem hz', Complex.ofReal_zero, zero_mul, sub_zero, ← mul_div_assoc]
    change ‖W/(a-b)‖ ≤ 2 * ‖W/a‖ ∧ ‖W/(a-b)-W/a‖ ≤ (2*|h|/(c*ε)) * ‖W/a‖
    refine ⟨?_, ?_⟩
    · simp only [norm_div]
      calc
        ‖W‖ / ‖a-b‖ ≤ ‖W‖ / (‖a‖/2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (half_pos ha) hd
        _ = 2 * (‖W‖ / ‖a‖) := by ring
    · rw [show W/(a-b)-W/a = (b/(a-b))*(W/a) by field_simp [ha',had']; ring,
        norm_mul, norm_div]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc
        ‖b‖ / ‖a-b‖ ≤ |h| / ‖a-b‖ := div_le_div_of_nonneg_right hb had.le
        _ ≤ |h| / (c*ε/2) := div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hcε) (by linarith)
        _ = 2*|h|/(c*ε) := by ring
  · simp only [cauchyTouchingTrimKernel, indicator_of_notMem hz, sub_self, norm_zero]
    constructor <;> positivity

/-- Monotonicity of the weighted-Schur data under a quantitative pointwise
domination. In particular it reuses the established π Schur integral. -/
theorem CauchyWeightedSchurData.of_norm_le_const_mul
    {μ : Measure ℝ} {K J : ℝ × ℝ → ℂ} {p : ℝ → ℝ} {C a : ℝ}
    (D : CauchyWeightedSchurData μ K p C) (hJ : Measurable J)
    (ha : 0 ≤ a) (hJK : ∀ z, ‖J z‖ ≤ a * ‖K z‖) :
    CauchyWeightedSchurData μ J p (a*C) := by
  have hrow (u : ℝ → ℝ × ℝ) (hu : Measurable u) (x : ℝ)
      (hx : Integrable (fun y => ‖K (u y)‖ * p y) μ ∧
        (∫ y, ‖K (u y)‖ * p y ∂μ) ≤ C * p x) :
      Integrable (fun y => ‖J (u y)‖ * p y) μ ∧
        (∫ y, ‖J (u y)‖ * p y ∂μ) ≤ (a*C) * p x := by
    have hineq (y : ℝ) : ‖J (u y)‖ * p y ≤ a * (‖K (u y)‖ * p y) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hJK _) (D.weight_nonneg _)
    have hI : Integrable (fun y => ‖J (u y)‖ * p y) μ :=
      (hx.1.const_mul a).mono' (((hJ.comp hu).norm.mul D.weight_measurable).aestronglyMeasurable)
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (D.weight_nonneg _))]
          exact hineq y)
    refine ⟨hI, (integral_mono_ae hI (hx.1.const_mul a) (ae_of_all _ hineq)).trans ?_⟩
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.2 ha
  exact ⟨hJ, D.weight_measurable, D.weight_nonneg, D.weight_pos, mul_nonneg ha D.bound_nonneg,
    D.row.mono (fun s hs => hrow _ (measurable_const.prodMk measurable_id) s hs),
    D.col.mono (fun t ht => hrow _ (measurable_id.prodMk measurable_const) t ht)⟩


/-- Row formula for a displaced block, using the physical arclength measure.
It is only asserted to be an L² operator after the required trim. -/
def cauchyTouchingTrimPhysical (γ η n w : ℝ → ℂ) (σ : ℂ) (ε L M h : ℝ)
    (f : CauchyPositiveL2) : ℝ → ℂ :=
  (Ioc 0 L ∩ Ici ε).indicator fun s => ∫ t in Ioc 0 M,
    (cauchyArcCauchyScale σ * (w t / (η t - γ s - (h : ℂ) * n s))) * f t

theorem cauchyTouchingTrimKernel_integral_apply
    (γ η n w : ℝ → ℂ) (σ : ℂ) (ε L M h : ℝ) (f : CauchyPositiveL2) (s : ℝ) :
    (∫ t, cauchyTouchingTrimKernel γ η n w σ ε L M h (s,t) * f t ∂cauchyRayMeasure) =
      cauchyTouchingTrimPhysical γ η n w σ ε L M h f s := by
  have hμ : cauchyRayMeasure.restrict (Ioc 0 M) = volume.restrict (Ioc 0 M) :=
    Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  by_cases hs : s ∈ Ioc 0 L ∩ Ici ε
  · rw [cauchyTouchingTrimPhysical, indicator_of_mem hs, ← hμ, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    change cauchyTouchingTrimKernel γ η n w σ ε L M h (s,t) * f t =
      (Ioc 0 M).indicator
        (fun u => (cauchyArcCauchyScale σ * (w u / (η u - γ s - (h : ℂ) * n s))) * f u) t
    by_cases ht : t ∈ Ioc 0 M
    · have hst : (s,t) ∈ cauchyTouchingTrimSupport ε L M := ⟨hs,ht⟩
      rw [cauchyTouchingTrimKernel, indicator_of_mem hst, indicator_of_mem ht]
    · have hst : (s,t) ∉ cauchyTouchingTrimSupport ε L M := fun hz => ht hz.2
      rw [cauchyTouchingTrimKernel, indicator_of_notMem hst, zero_mul, indicator_of_notMem ht]
  · have hst (t : ℝ) : (s,t) ∉ cauchyTouchingTrimSupport ε L M := fun hz => hs hz.1
    simp only [cauchyTouchingTrimPhysical, indicator_of_notMem hs, cauchyTouchingTrimKernel,
      indicator_of_notMem (hst _), zero_mul, integral_zero]

abbrev CauchyPositiveOp := CauchyPositiveL2 →L[ℂ] CauchyPositiveL2

/-- Representation including existence of the actual integral on almost
every output row. -/
def CauchyPositiveKernelRep (K : ℝ × ℝ → ℂ) (T : CauchyPositiveOp) : Prop :=
  ∀ f : CauchyPositiveL2, (∀ᵐ s ∂cauchyRayMeasure, Integrable (fun t => K (s,t) * f t) cauchyRayMeasure) ∧
    (T f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] fun s => ∫ t, K (s,t) * f t ∂cauchyRayMeasure

private theorem cauchyPositiveKernelRep_sub_eq {K J : ℝ × ℝ → ℂ} {T U V : CauchyPositiveOp}
    (hT : CauchyPositiveKernelRep K T) (hU : CauchyPositiveKernelRep J U)
    (hV : CauchyPositiveKernelRep (K-J) V) : T - U = V := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (T f) (U f), (hT f).1, (hU f).1, (hT f).2, (hU f).2, (hV f).2]
    with s hsub hiT hiU hrT hrU hrV
  change (T f - U f) s = V f s
  rw [hsub, Pi.sub_apply, hrT, hrU, hrV, ← integral_sub hiT hiU]
  simp only [Pi.sub_apply, sub_mul]

/-- On each fixed trim, the physical displaced operators converge in
operator norm as h tends to zero (h may be positive or negative).
The norm estimate already includes the physical factor 1/(2πi).
The arbitrary values of the parameterized operator outside the safe
neighborhood are not claimed to be physical. -/
theorem cauchyTouchingTrim_operator_limit
    {γ η v n w : ℝ → ℂ} {σ : ℂ} {L M c ε : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    (hσ : ‖σ‖ = 1) (hc : 0 < c) (hε : 0 < ε)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖)
    (hnc : ContinuousOn n (Icc 0 L)) (hn : ∀ s ∈ Icc 0 L, ‖n s‖ ≤ 1) :
    ∃ T : ℝ → CauchyPositiveOp,
      (∀ h, |h| ≤ c*ε/2 → ‖T h - T 0‖ ≤ |h|/(c^2*ε)) ∧
      (∀ h, |h| ≤ c*ε/2 → ∀ f,
        (∀ᵐ s ∂cauchyRayMeasure, Integrable
          (fun t => cauchyTouchingTrimKernel γ η n w σ ε L M h (s,t) * f t) cauchyRayMeasure) ∧
        (T h f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] cauchyTouchingTrimPhysical γ η n w σ ε L M h f) ∧
      Tendsto T (𝓝 0) (𝓝 (T 0)) := by
  classical
  let _ : SFinite cauchyRayMeasure := by unfold cauchyRayMeasure; infer_instance
  let K := cauchyTouchingTrimKernel γ η n w σ ε L M
  have hm (h : ℝ) : Measurable (K h) := cauchyTouchingTrimKernel_measurable A B hnc σ ε h
  have D := cauchyTouchingArc_schurData hσ A B hc hsep
  have hBd (h : ℝ) (hh : |h| ≤ c*ε/2) (z : ℝ × ℝ) :=
    cauchyTouchingTrimKernel_bounds (γ := γ) (η := η) (σ := σ) (w := w) hc hε hsep hn hh z
  have he (h : ℝ) (hh : |h| ≤ c*ε/2) : ∃ T : CauchyPositiveOp, CauchyPositiveKernelRep (K h) T := by
    obtain ⟨T, _, hT⟩ := cauchyWeightedSchur_operator
      (D.of_norm_le_const_mul (hm h) (by norm_num : (0 : ℝ) ≤ 2) fun z => (hBd h hh z).1)
    exact ⟨T,hT⟩
  let T (h : ℝ) : CauchyPositiveOp := if hh : |h| ≤ c*ε/2 then (he h hh).choose else 0
  have hRep (h : ℝ) (hh : |h| ≤ c*ε/2) : CauchyPositiveKernelRep (K h) (T h) := by
    unfold T
    rw [dite_eq_left hh]
    exact (he h hh).choose_spec
  have h0 : |(0 : ℝ)| ≤ c*ε/2 := by rw [abs_zero]; positivity
  have hnorm (h : ℝ) (hh : |h| ≤ c*ε/2) : ‖T h - T 0‖ ≤ |h|/(c^2*ε) := by
    have hm' : Measurable (K h - K 0) := (hm h).sub (hm 0)
    obtain ⟨V,hV,hRV⟩ := cauchyWeightedSchur_operator
      (D.of_norm_le_const_mul hm' (by positivity : 0 ≤ (2*|h|/(c*ε))) fun z => (hBd h hh z).2)
    rw [cauchyPositiveKernelRep_sub_eq (hRep h hh) (hRep 0 h0) hRV]
    convert hV using 1
    field_simp [hc.ne', hε.ne']
  refine ⟨T, hnorm, ?_, ?_⟩
  · intro h hh f
    exact ⟨(hRep h hh f).1, (hRep h hh f).2.trans
      (ae_of_all _ (cauchyTouchingTrimKernel_integral_apply γ η n w σ ε L M h f))⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.2
    have hevent : ∀ᶠ h : ℝ in 𝓝 0, |h| < c*ε/2 := by
      exact Metric.eventually_nhds_iff.2 ⟨c*ε/2, by positivity, fun h hh => by
        rwa [Real.dist_0_eq_abs] at hh⟩
    have hcont : Continuous (fun h : ℝ => |h|/(c^2*ε)) := continuous_abs.div_const _
    have ht : Tendsto (fun h : ℝ => |h|/(c^2*ε)) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero, zero_div] using hcont.tendsto 0
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hevent.mono fun h hh => hnorm h hh.le) ht


/-- Trimming changes no row at a target point beyond the trim. -/
theorem cauchyTouchingTrimKernel_eq_at_interior (γ η n w : ℝ → ℂ) (σ : ℂ)
    {ε L M h s t : ℝ} (hs : 0 ≤ s) (hεs : ε ≤ s) :
    cauchyTouchingTrimKernel γ η n w σ ε L M h (s,t) =
      cauchyTouchingTrimKernel γ η n w σ 0 L M h (s,t) := by
  have he : (s,t) ∈ cauchyTouchingTrimSupport ε L M ↔
      (s,t) ∈ cauchyTouchingTrimSupport 0 L M :=
    ⟨fun hz => ⟨⟨hz.1.1, hs⟩, hz.2⟩, fun hz => ⟨⟨hz.1.1,hεs⟩,hz.2⟩⟩
  by_cases hz : (s,t) ∈ cauchyTouchingTrimSupport ε L M
  · rw [cauchyTouchingTrimKernel, cauchyTouchingTrimKernel, indicator_of_mem hz, indicator_of_mem (he.1 hz)]
  · rw [cauchyTouchingTrimKernel, cauchyTouchingTrimKernel, indicator_of_notMem hz,
      indicator_of_notMem (fun hz0 => hz (he.2 hz0))]

/-- At almost every target point, the raw fixed-normal row is well-defined
for all sufficiently small displacements (the admissible size can depend
on the point). Its limit is the previously bounded untrimmed block from
either sign, rather than a new extension of the operator. This conclusion
does not assert global L² boundedness for the raw displaced formula. -/
theorem cauchyTouching_offDiagonal_ae_normal_limit
    {γ η v n w : ℝ → ℂ} {σ : ℂ} {L M c : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    (hσ : ‖σ‖ = 1) (hc : 0 < c)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖)
    (hnc : ContinuousOn n (Icc 0 L)) (hn : ∀ s ∈ Icc 0 L, ‖n s‖ ≤ 1) :
    ∃ T : CauchyPositiveOp, ‖T‖ ≤ 1/(2*c) ∧
      CauchyPositiveKernelRep (cauchyTouchingArcKernel γ η w σ L M) T ∧
      ∀ f : CauchyPositiveL2, ∀ᵐ s ∂cauchyRayMeasure,
        (∀ h, |h| ≤ c*s/2 → Integrable
          (fun t => cauchyTouchingTrimKernel γ η n w σ 0 L M h (s,t) * f t) cauchyRayMeasure) ∧
        Tendsto (fun h => cauchyTouchingTrimPhysical γ η n w σ 0 L M h f s)
          (𝓝 0) (𝓝 (T f s)) := by
  let _ : SFinite cauchyRayMeasure := by unfold cauchyRayMeasure; infer_instance
  let K := cauchyTouchingTrimKernel γ η n w σ 0 L M
  have hK0 : K 0 = cauchyTouchingArcKernel γ η w σ L M :=
    cauchyTouchingTrimKernel_zero_trim_zero γ η n w σ L M
  obtain ⟨T, hT, hRep⟩ := cauchyWeightedSchur_operator (cauchyTouchingArc_schurData hσ A B hc hsep)
  refine ⟨T,hT,hRep,fun f => ?_⟩
  have haepos : ∀ᵐ s ∂cauchyRayMeasure, 0 < s := ae_restrict_mem measurableSet_Ioi
  filter_upwards [haepos, (hRep f).1, (hRep f).2] with s hs hi hr
  rw [← hK0] at hi hr
  let F (h t : ℝ) : ℂ := K h (s,t) * f t
  have hFm (h : ℝ) : Measurable (F h) :=
    ((cauchyTouchingTrimKernel_measurable A B hnc σ 0 h).comp
      (measurable_const.prodMk measurable_id)).mul (Lp.stronglyMeasurable f).measurable
  have hb (h : ℝ) (hh : |h| ≤ c*s/2) (t : ℝ) :
      ‖K h (s,t)‖ ≤ 2 * ‖K 0 (s,t)‖ ∧
      ‖K h (s,t) - K 0 (s,t)‖ ≤ (2*|h|/(c*s)) * ‖K 0 (s,t)‖ := by
    have H := cauchyTouchingTrimKernel_bounds (σ := σ) (w := w) hc hs hsep hn hh (s,t)
    rw [← hK0, cauchyTouchingTrimKernel_eq_at_interior γ η n w σ hs.le le_rfl,
      cauchyTouchingTrimKernel_eq_at_interior γ η n w σ hs.le le_rfl] at H
    exact H
  have hInt (h : ℝ) (hh : |h| ≤ c*s/2) : Integrable (F h) cauchyRayMeasure := by
    refine (hi.norm.const_mul 2).mono' (hFm h).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    change ‖K h (s,t) * f t‖ ≤ 2 * ‖K 0 (s,t) * f t‖
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb h hh t).1 (norm_nonneg _)
  let A (h : ℝ) : ℂ := ∫ t, F h t ∂cauchyRayMeasure
  let R : ℝ := ∫ t, ‖F 0 t‖ ∂cauchyRayMeasure
  have he (h : ℝ) : A h = cauchyTouchingTrimPhysical γ η n w σ 0 L M h f s :=
    cauchyTouchingTrimKernel_integral_apply γ η n w σ 0 L M h f s
  refine ⟨hInt, ?_⟩
  rw [hr]
  change Tendsto _ (𝓝 0) (𝓝 (A 0))
  simp only [← he]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hnorm (h : ℝ) (hh : |h| ≤ c*s/2) : ‖A h - A 0‖ ≤ (2*|h|/(c*s)) * R := by
    have hI : Integrable (fun t => F h t - F 0 t) cauchyRayMeasure := (hInt h hh).sub hi
    change ‖(∫ t, F h t ∂cauchyRayMeasure) - (∫ t, F 0 t ∂cauchyRayMeasure)‖ ≤ _
    rw [← integral_sub (hInt h hh) hi, show (2*|h|/(c*s)) * R =
      ∫ t, (2*|h|/(c*s)) * ‖F 0 t‖ ∂cauchyRayMeasure by rw [integral_const_mul]]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hI.norm (hi.norm.const_mul _) (ae_of_all _ fun t => ?_))
    change ‖K h (s,t)*f t - K 0 (s,t)*f t‖ ≤ (2*|h|/(c*s)) * ‖K 0 (s,t)*f t‖
    rw [← sub_mul, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb h hh t).2 (norm_nonneg _)
  have hevent : ∀ᶠ h : ℝ in 𝓝 0, |h| < c*s/2 := by
    exact Metric.eventually_nhds_iff.2 ⟨c*s/2, by positivity, fun h hh => by
      rwa [Real.dist_0_eq_abs] at hh⟩
  have hcont : Continuous (fun h : ℝ => (2*|h|/(c*s)) * R) :=
    ((continuous_const.mul continuous_abs).div_const _).mul continuous_const
  have ht : Tendsto (fun h : ℝ => (2*|h|/(c*s)) * R) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_div, zero_mul] using hcont.tendsto 0
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hevent.mono fun h hh => hnorm h hh.le) ht

/-- Countable exhaustion of the positive parameter line. In particular,
a sectorwise L² trace characterized on each positive trim has no ambiguity
left at the endpoint in L². -/
theorem cauchyTouching_trace_unique_of_trims (f g : CauchyPositiveL2)
    (h : ∀ ε > (0 : ℝ), ∀ᵐ s ∂cauchyRayMeasure, ε ≤ s → f s = g s) : f = g := by
  have hall : ∀ᵐ s ∂cauchyRayMeasure, ∀ n : ℕ, (↑n+1 : ℝ)⁻¹ ≤ s → f s = g s :=
    ae_all_iff.2 fun n => h (↑n+1)⁻¹ (by positivity)
  have hp : ∀ᵐ s ∂cauchyRayMeasure, 0 < s := ae_restrict_mem measurableSet_Ioi
  apply Lp.ext
  filter_upwards [hall,hp] with s hs hs0
  obtain ⟨n, hn⟩ := exists_nat_gt s⁻¹
  have hd : 0 < (n : ℝ) + 1 := by positivity
  apply hs n
  exact (inv_anti₀ (inv_pos.mpr hs0) (show s⁻¹ ≤ (n : ℝ)+1 by linarith)).trans_eq (inv_inv s)


/-- Quantitative comparison in the explicit (s+t)⁻¹ majorant, including
the Cauchy normalization. Before normalization the coefficient is
exactly the stated bound 2|h|/(c² ε). -/
theorem cauchyTouchingTrimKernel_difference_majorant
    {γ η n w : ℝ → ℂ} {σ : ℂ} {L M c ε h : ℝ}
    (hσ : ‖σ‖ = 1) (B : CauchyFiniteArcData η w M)
    (hc : 0 < c) (hε : 0 < ε)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖)
    (hn : ∀ s ∈ Icc 0 L, ‖n s‖ ≤ 1) (hh : |h| ≤ c*ε/2)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖cauchyTouchingTrimKernel γ η n w σ ε L M h (s,t) -
      cauchyTouchingTrimKernel γ η n w σ ε L M 0 (s,t)‖ ≤
      ((2*Real.pi)⁻¹ * (2*|h|/(c^2*ε))) * (s+t)⁻¹ := by
  calc
    _ ≤ (2*|h|/(c*ε)) * ‖cauchyTouchingArcKernel γ η w σ L M (s,t)‖ :=
      (cauchyTouchingTrimKernel_bounds hc hε hsep hn hh (s,t)).2
    _ ≤ (2*|h|/(c*ε)) * (((2*Real.pi)⁻¹ * c⁻¹) * (s+t)⁻¹) :=
      mul_le_mul_of_nonneg_left (cauchyTouchingArcKernel_norm_le hσ B hc hsep hs ht) (by positivity)
    _ = _ := by
      field_simp [hc.ne', hε.ne', Real.pi_ne_zero, (add_pos hs ht).ne']

/-- The undisplaced trimmed operator is precisely restriction of the
verified untrimmed boundary operator, on every interior point beyond ε. -/
theorem cauchyTouching_trim_boundary_agree
    {γ η n w : ℝ → ℂ} {σ : ℂ} {ε L M : ℝ}
    {U T : CauchyPositiveOp}
    (hU : ∀ f : CauchyPositiveL2,
      (U f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] cauchyTouchingTrimPhysical γ η n w σ ε L M 0 f)
    (hT : CauchyPositiveKernelRep (cauchyTouchingArcKernel γ η w σ L M) T)
    (f : CauchyPositiveL2) :
    ∀ᵐ s ∂cauchyRayMeasure, ε ≤ s → U f s = T f s := by
  have hp : ∀ᵐ s ∂cauchyRayMeasure, 0 < s := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hU f, (hT f).2, hp] with s hUs hTs hs hε
  rw [hUs, hTs, ← cauchyTouchingTrimKernel_integral_apply,
    ← cauchyTouchingTrimKernel_zero_trim_zero γ η n w σ L M]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change cauchyTouchingTrimKernel γ η n w σ ε L M 0 (s,t) * f t =
      cauchyTouchingTrimKernel γ η n w σ 0 L M 0 (s,t) * f t
    rw [cauchyTouchingTrimKernel_eq_at_interior γ η n w σ hs.le hε]

end Nuttall.DeficitI
