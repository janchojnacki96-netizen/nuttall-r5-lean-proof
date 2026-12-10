import Nuttall.DeficitICauchyOppositeRayOperator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set Filter

/-- A finite unit-speed parametrization, including the endpoint from
which the parameter is measured. The orientation factor is separate. -/
structure CauchyFiniteArcData (γ v : ℝ → ℂ) (L : ℝ) : Prop where
  length_nonneg : 0 ≤ L
  tangent : ∀ s ∈ Icc 0 L, HasDerivAt γ (v s) s
  tangent_continuous : ContinuousOn v (Icc 0 L)
  tangent_unit : ∀ s ∈ Icc 0 L, ‖v s‖ = 1

theorem CauchyFiniteArcData.continuousOn
    {γ v : ℝ → ℂ} {L : ℝ} (D : CauchyFiniteArcData γ v L) :
    ContinuousOn γ (Icc 0 L) :=
  fun s hs => (D.tangent s hs).continuousAt.continuousWithinAt

/-- Signed projection on a chosen complex unit direction. -/
def cauchyArcUnitProjection (ω : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) ((starRingEnd ℂ) ω))

theorem cauchyArcUnitProjection_le_norm (ω z : ℂ) (hω : ‖ω‖ = 1) :
    cauchyArcUnitProjection ω z ≤ ‖z‖ := by
  change (((starRingEnd ℂ) ω) * z).re ≤ ‖z‖
  calc
    _ ≤ ‖((starRingEnd ℂ) ω) * z‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_conj, hω, one_mul]

private theorem cauchyArc_projection_displacement
    {γ v : ℝ → ℂ} {L c : ℝ} (D : CauchyFiniteArcData γ v L)
    (P : ℂ →L[ℝ] ℝ) (hP : ∀ x ∈ Icc 0 L, c ≤ P (v x))
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    c*s ≤ P (γ s) - P (γ 0) := by
  let G (x : ℝ) := P (γ x) - c*x
  have hd (x : ℝ) (hx : x ∈ Icc 0 L) : HasDerivAt G (P (v x)-c) x := by
    have hg := P.hasFDerivAt.comp_hasDerivAt x (D.tangent x hx)
    have hc : HasDerivAt (fun y : ℝ => c*y) c x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
    exact hg.sub hc
  have hm : MonotoneOn G (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact sub_nonneg.mpr (hP x (interior_subset hx))
  have hg := hm (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, D.length_nonneg⟩) hs hs.1
  dsimp only [G] at hg
  linarith

/-- Two curves sharing their base point and pointing in opposite sectors
in the fixed projected direction satisfy the required chord separation.
Only inequalities on actual tangents enter this geometric bridge. -/
theorem cauchyTouchingArc_separation_of_projected_tangents
    {γ η v w : ℝ → ℂ} {L M c : ℝ} {ω : ℂ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    (hω : ‖ω‖ = 1) (hjoin : γ 0 = η 0)
    (hplus : ∀ s ∈ Icc 0 L, c ≤ cauchyArcUnitProjection ω (v s))
    (hminus : ∀ t ∈ Icc 0 M, cauchyArcUnitProjection ω (w t) ≤ -c)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 M) :
    c * (s+t) ≤ ‖γ s - η t‖ := by
  let P := cauchyArcUnitProjection ω
  have h1 := cauchyArc_projection_displacement A P hplus hs
  have h2 := cauchyArc_projection_displacement B (-P)
    (fun x hx => by
      change c ≤ -(P (w x))
      have hx' : P (w x) ≤ -c := hminus x hx
      linarith) ht
  change c*t ≤ -(P (η t)) - -(P (η 0)) at h2
  rw [hjoin] at h1
  exact (show c * (s+t) ≤ P (γ s - η t) by rw [map_sub]; linarith).trans
    (cauchyArcUnitProjection_le_norm ω _ hω)

/-- The physical off-diagonal Cauchy block, extended by zero outside the
two finite positive parameter intervals. -/
def cauchyTouchingArcKernel (γ η w : ℝ → ℂ) (σ : ℂ) (L M : ℝ) (x : ℝ × ℝ) : ℂ :=
  (Ioc 0 L ×ˢ Ioc 0 M).indicator
    (fun z => cauchyArcCauchyScale σ * (w z.2 / (η z.2 - γ z.1))) x

theorem cauchyTouchingArcKernel_measurable
    {γ η v w : ℝ → ℂ} {σ : ℂ} {L M c : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M) (hc : 0 < c)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖) :
    Measurable (cauchyTouchingArcKernel γ η w σ L M) := by
  classical
  let D := Ioc (0 : ℝ) L ×ˢ Ioc 0 M
  have hm : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hfs : MapsTo Prod.fst D (Icc 0 L) := fun _ hz => ⟨hz.1.1.le, hz.1.2⟩
  have hsn : MapsTo Prod.snd D (Icc 0 M) := fun _ hz => ⟨hz.2.1.le, hz.2.2⟩
  have hden (z : ℝ × ℝ) (hz : z ∈ D) : η z.2 - γ z.1 ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_sub_rev]
    exact (mul_pos hc (add_pos hz.1.1 hz.2.1)).trans_le (hsep _ hz.1 _ hz.2)
  have hc' : ContinuousOn (fun z : ℝ × ℝ => η z.2 - γ z.1) D :=
    (B.continuousOn.comp continuous_snd.continuousOn hsn).sub
      (A.continuousOn.comp continuous_fst.continuousOn hfs)
  have hw : ContinuousOn (fun z : ℝ × ℝ => w z.2) D :=
    B.tangent_continuous.comp continuous_snd.continuousOn hsn
  have hp : ContinuousOn
      (fun z : ℝ × ℝ => cauchyArcCauchyScale σ * (w z.2 / (η z.2 - γ z.1))) D := by
    simpa only [Pi.mul_def, Pi.div_def] using
      (continuousOn_const (c := cauchyArcCauchyScale σ)).mul (hw.div hc' hden)
  have hM := hp.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) hm
  have he : cauchyTouchingArcKernel γ η w σ L M =
      D.piecewise (fun z => cauchyArcCauchyScale σ * (w z.2 / (η z.2 - γ z.1))) (fun _ => 0) := by
    funext z
    unfold cauchyTouchingArcKernel
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz, piecewise_eq_of_mem _ _ _ hz]
    · rw [indicator_of_notMem hz, piecewise_eq_of_notMem _ _ _ hz]
  rwa [he]

private theorem touchingArc_scale_norm {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ‖cauchyArcCauchyScale σ‖ = (2 * Real.pi)⁻¹ := by
  rw [cauchyArcCauchyScale, norm_div, hσ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi), one_div]

theorem cauchyTouchingArcKernel_norm_le
    {γ η w : ℝ → ℂ} {σ : ℂ} (hσ : ‖σ‖ = 1) {L M c : ℝ}
    (B : CauchyFiniteArcData η w M) (hc : 0 < c)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖cauchyTouchingArcKernel γ η w σ L M (s,t)‖ ≤ ((2 * Real.pi)⁻¹ * c⁻¹) * (s+t)⁻¹ := by
  by_cases hz : (s,t) ∈ Ioc 0 L ×ˢ Ioc 0 M
  · rw [cauchyTouchingArcKernel, indicator_of_mem hz, norm_mul, norm_div, touchingArc_scale_norm hσ,
      B.tangent_unit t ⟨ht.le, hz.2.2⟩, one_div, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_inv, norm_sub_rev]
    exact inv_anti₀ (mul_pos hc (add_pos hs ht)) (hsep s hz.1 t hz.2)
  · rw [cauchyTouchingArcKernel, indicator_of_notMem hz, norm_zero]
    positivity

private theorem touchingSchur_budget
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    let f := fun t => ((2 * Real.pi)⁻¹ * c⁻¹) * (s+t)⁻¹ * cauchyRayWeight t
    Integrable f cauchyRayMeasure ∧
      (∫ t, f t ∂cauchyRayMeasure) = (1/(2*c)) * cauchyRayWeight s := by
  intro f
  have hI : (∫ t, (√t)⁻¹ / (s+t) ∂cauchyRayMeasure) = Real.pi * (√s)⁻¹ :=
    integral_touchingSchurWeight hs
  have h0 : 0 < Real.pi * (√s)⁻¹ := by positivity
  have hInt : Integrable (fun t => (√t)⁻¹ / (s+t)) cauchyRayMeasure := by
    by_contra hn
    rw [integral_undef hn] at hI
    exact h0.ne' hI.symm
  have he : f = fun t => ((2 * Real.pi)⁻¹ * c⁻¹) * ((√t)⁻¹ / (s+t)) := by
    ext t
    simp only [f, cauchyRayWeight, div_eq_mul_inv]
    ring
  rw [he]
  refine ⟨hInt.const_mul _, ?_⟩
  rw [integral_const_mul, hI, cauchyRayWeight]
  field_simp [Real.pi_ne_zero, hc.ne']

private theorem touchingSchur_row_bound
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) {g : ℝ → ℂ}
    (hg : Measurable g)
    (hpt : ∀ᵐ t ∂cauchyRayMeasure, ‖g t‖ ≤ ((2 * Real.pi)⁻¹ * c⁻¹) * (s+t)⁻¹) :
    Integrable (fun t => ‖g t‖ * cauchyRayWeight t) cauchyRayMeasure ∧
      (∫ t, ‖g t‖ * cauchyRayWeight t ∂cauchyRayMeasure) ≤ (1/(2*c)) * cauchyRayWeight s := by
  obtain ⟨hB,hBI⟩ := touchingSchur_budget hc hs
  have hp : Measurable cauchyRayWeight := Real.continuous_sqrt.measurable.inv
  have hpn (t : ℝ) : 0 ≤ cauchyRayWeight t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hbound := hpt.mono fun t ht => mul_le_mul_of_nonneg_right ht (hpn t)
  have hI : Integrable (fun t => ‖g t‖ * cauchyRayWeight t) cauchyRayMeasure := by
    refine hB.mono' (hg.norm.mul hp).aestronglyMeasurable ?_
    exact hbound.mono fun t ht => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hpn t))]
  exact ⟨hI, (integral_mono_ae hI hB hbound).trans_eq hBI⟩

theorem cauchyTouchingArc_schurData
    {γ η v w : ℝ → ℂ} {σ : ℂ} (hσ : ‖σ‖ = 1) {L M c : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M) (hc : 0 < c)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖) :
    CauchyWeightedSchurData cauchyRayMeasure (cauchyTouchingArcKernel γ η w σ L M)
      cauchyRayWeight (1/(2*c)) := by
  let K := cauchyTouchingArcKernel γ η w σ L M
  have hK : Measurable K := cauchyTouchingArcKernel_measurable A B hc hsep
  have hpos : ∀ᵐ s ∂cauchyRayMeasure, 0 < s := ae_restrict_mem measurableSet_Ioi
  refine ⟨hK, Real.continuous_sqrt.measurable.inv, fun s => inv_nonneg.mpr (Real.sqrt_nonneg _),
    hpos.mono (fun _ hs => inv_pos.mpr (Real.sqrt_pos.mpr hs)), by positivity, ?_, ?_⟩
  · filter_upwards [hpos] with s hs
    apply touchingSchur_row_bound hc hs (hK.comp (measurable_const.prodMk measurable_id))
    exact hpos.mono (fun t ht => cauchyTouchingArcKernel_norm_le hσ B hc hsep hs ht)
  · filter_upwards [hpos] with t ht
    apply touchingSchur_row_bound hc ht (hK.comp (measurable_id.prodMk measurable_const))
    filter_upwards [hpos] with s hs
    rw [add_comm t s]
    exact cauchyTouchingArcKernel_norm_le hσ B hc hsep hs ht

/-- Common L² space for positive, including finite zero-extended, arc
parameter intervals. Its variable is the arclength from the endpoint. -/
abbrev CauchyPositiveL2 := Lp ℂ 2 cauchyRayMeasure

/-- The measured physical block, with input restricted to the finite
source arc and output zero elsewhere. -/
def touchingArcPhysicalApply
    (γ η w : ℝ → ℂ) (σ : ℂ) (L M : ℝ) (f : CauchyPositiveL2) : ℝ → ℂ :=
  (Ioc 0 L).indicator (fun s => ∫ t in Ioc 0 M,
    (cauchyArcCauchyScale σ * (w t / (η t - γ s))) * f t)

private theorem cauchyTouchingArc_integral_apply
    (γ η w : ℝ → ℂ) (σ : ℂ) (L M : ℝ) (f : CauchyPositiveL2) (s : ℝ) :
    (∫ t, cauchyTouchingArcKernel γ η w σ L M (s,t) * f t ∂cauchyRayMeasure) =
      touchingArcPhysicalApply γ η w σ L M f s := by
  have hμ : cauchyRayMeasure.restrict (Ioc 0 M) = volume.restrict (Ioc 0 M) :=
    Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  by_cases hs : s ∈ Ioc 0 L
  · rw [touchingArcPhysicalApply, indicator_of_mem hs, ← hμ, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ Ioc 0 M
    · simp [cauchyTouchingArcKernel, indicator_of_mem (show (s,t) ∈ Ioc 0 L ×ˢ Ioc 0 M from ⟨hs,ht⟩), ht]
    · simp [cauchyTouchingArcKernel, ht]
  · have hz (t : ℝ) : (s,t) ∉ Ioc 0 L ×ˢ Ioc 0 M := fun hz => hs hz.1
    simp only [touchingArcPhysicalApply, indicator_of_notMem hs, cauchyTouchingArcKernel,
      indicator_of_notMem (hz _), zero_mul, integral_zero]

/-- Physical L² Cauchy operator between finite touching arcs in the
specified order. No Hilbert–Schmidt comparison is invoked. -/
theorem cauchyTouchingArc_operator
    {γ η v w : ℝ → ℂ} {σ : ℂ} (hσ : ‖σ‖ = 1) {L M c : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M) (hc : 0 < c)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖) :
    ∃ T : CauchyPositiveL2 →L[ℂ] CauchyPositiveL2, ‖T‖ ≤ 1/(2*c) ∧
      ∀ f, (∀ᵐ s ∂cauchyRayMeasure, Integrable (fun t =>
        cauchyTouchingArcKernel γ η w σ L M (s,t) * f t) cauchyRayMeasure) ∧
        (T f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] touchingArcPhysicalApply γ η w σ L M f := by
  let _ : SFinite cauchyRayMeasure := by
    unfold cauchyRayMeasure
    infer_instance
  obtain ⟨T, hn, hrep⟩ := cauchyWeightedSchur_operator (cauchyTouchingArc_schurData hσ A B hc hsep)
  exact ⟨T, hn, fun f => ⟨(hrep f).1, (hrep f).2.trans
    (ae_of_all _ (cauchyTouchingArc_integral_apply γ η w σ L M f))⟩⟩

/-- A single separation certificate supplies the operators in both orders,
with independent choices of source orientation. -/
theorem cauchyTouchingArc_operators_both
    {γ η v w : ℝ → ℂ} {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) {L M c : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M) (hc : 0 < c)
    (hsep : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, c * (s+t) ≤ ‖γ s - η t‖) :
    ∃ T U : CauchyPositiveL2 →L[ℂ] CauchyPositiveL2, ‖T‖ ≤ 1/(2*c) ∧ ‖U‖ ≤ 1/(2*c) ∧
      (∀ f, (T f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] touchingArcPhysicalApply γ η w σ L M f) ∧
      (∀ f, (U f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] touchingArcPhysicalApply η γ v τ M L f) := by
  have hsep' (s : ℝ) (hs : s ∈ Ioc 0 M) (t : ℝ) (ht : t ∈ Ioc 0 L) :
      c * (s+t) ≤ ‖η s - γ t‖ := by
    rw [norm_sub_rev, add_comm s t]
    exact hsep t ht s hs
  obtain ⟨T, hT, hrepT⟩ := cauchyTouchingArc_operator hσ A B hc hsep
  obtain ⟨U, hU, hrepU⟩ := cauchyTouchingArc_operator hτ B A hc hsep'
  exact ⟨T,U,hT,hU,fun f => (hrepT f).2,fun f => (hrepU f).2⟩

end Nuttall.DeficitI
