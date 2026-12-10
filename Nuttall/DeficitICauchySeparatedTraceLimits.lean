import Nuttall.DeficitICauchySeparatedBlocks

/-!
# Displaced physical traces for separated Cauchy blocks

A positive undeformed gap is sufficient under any measurable target
displacement field of norm at most one. The resolvent difference is
estimated relative to the existing square-integrable kernel, including
its original tails. No assertion here applies at zero gap.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Nuttall.DeficitI

/-- An upper bound for the square root of the total squared kernel mass. -/
structure CauchySquareKernelEnergy (μ ν : Measure ℝ) (K : ℝ × ℝ → ℂ) (B : ℝ) : Prop where
  kernel_measurable : Measurable K
  integrable_sq : Integrable (fun z => ‖K z‖^2) (μ.prod ν)
  bound_nonneg : 0 ≤ B
  integral_le : (∫ z, ‖K z‖^2 ∂(μ.prod ν)) ≤ B^2

/-- A quantitative comparison of square energies without repeating the
geometry or tail integrals for the dominated kernel. -/
theorem CauchySquareKernelEnergy.of_norm_le_const_mul
    {μ ν : Measure ℝ} {K J : ℝ × ℝ → ℂ} {B a : ℝ}
    (D : CauchySquareKernelEnergy μ ν K B) (hJ : Measurable J)
    (ha : 0 ≤ a) (hJK : ∀ z, ‖J z‖ ≤ a * ‖K z‖) :
    CauchySquareKernelEnergy μ ν J (a*B) := by
  have hp (z : ℝ × ℝ) : ‖J z‖^2 ≤ a^2 * ‖K z‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hJK z) 2
  have hi := D.integrable_sq.const_mul (a^2)
  have hj : Integrable (fun z => ‖J z‖^2) (μ.prod ν) :=
    hi.mono' (hJ.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖J z‖)]
      exact hp z)
  refine ⟨hJ,hj,mul_nonneg ha D.bound_nonneg,(integral_mono hj hi hp).trans ?_⟩
  rw [integral_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left D.integral_le (sq_nonneg _)

/-- A bounded operator implementing the actual a.e. row integrals. -/
def CauchySquareKernelRep (μ ν : Measure ℝ) (K : ℝ × ℝ → ℂ)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ f : Lp ℂ 2 ν, (∀ᵐ s ∂μ, Integrable (fun t => K (s,t) * f t) ν) ∧
    (T f : ℝ → ℂ) =ᵐ[μ] fun s => ∫ t, K (s,t) * f t ∂ν

theorem CauchySquareKernelEnergy.operator
    {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {K : ℝ × ℝ → ℂ} {B : ℝ} (D : CauchySquareKernelEnergy μ ν K B) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, ‖T‖ ≤ B ∧ CauchySquareKernelRep μ ν K T := by
  obtain ⟨T, hn, hrep⟩ := cauchySquareKernel_operator D.kernel_measurable D.integrable_sq
    (sq_nonneg _) D.integral_le
  exact ⟨T, hn.trans_eq (Real.sqrt_sq D.bound_nonneg),hrep⟩

theorem CauchySquareKernelRep.unique
    {μ ν : Measure ℝ} {K : ℝ × ℝ → ℂ} {T U : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ}
    (hT : CauchySquareKernelRep μ ν K T) (hU : CauchySquareKernelRep μ ν K U) : T = U := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (hT f).2.trans (hU f).2.symm

private theorem cauchySquareKernelRep_sub_eq
    {μ ν : Measure ℝ} {K J : ℝ × ℝ → ℂ} {T U V : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ}
    (hT : CauchySquareKernelRep μ ν K T) (hU : CauchySquareKernelRep μ ν J U)
    (hV : CauchySquareKernelRep μ ν (K-J) V) : T-U = V := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (T f) (U f), (hT f).1, (hU f).1, (hT f).2, (hU f).2, (hV f).2]
    with s hsub hiT hiU hrT hrU hrV
  change (T f - U f) s = V f s
  rw [hsub, Pi.sub_apply, hrT, hrU, hrV, ← integral_sub hiT hiU]
  simp only [Pi.sub_apply, sub_mul]

/-- Lift a relative kernel comparison to a two-sided operator-norm
limit. Values outside the specified displacement neighborhood are arbitrary. -/
theorem cauchySquareKernel_operator_family
    {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {δ B : ℝ} (hδ : 0 < δ)
    (K : ℝ → ℝ × ℝ → ℂ) (hK : ∀ h, Measurable (K h))
    (D : CauchySquareKernelEnergy μ ν (K 0) B)
    (hdiff : ∀ h, |h| ≤ δ/2 → ∀ z, ‖K h z - K 0 z‖ ≤ (2*|h|/δ) * ‖K 0 z‖) :
    ∃ T : ℝ → (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ),
      ‖T 0‖ ≤ B ∧
      (∀ h, |h| ≤ δ/2 → CauchySquareKernelRep μ ν (K h) (T h)) ∧
      (∀ h, |h| ≤ δ/2 → ‖T h - T 0‖ ≤ (2*|h|/δ) * B) ∧
      Tendsto T (𝓝 0) (𝓝 (T 0)) := by
  classical
  have he (h : ℝ) (hh : |h| ≤ δ/2) :
      ∃ U : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, CauchySquareKernelRep μ ν (K h) U := by
    have H (z : ℝ × ℝ) : ‖K h z‖ ≤ 2 * ‖K 0 z‖ := by
      have ha : 2*|h|/δ ≤ 1 := (div_le_iff₀ hδ).2 (by linarith)
      have hd' := (hdiff h hh z).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      rw [one_mul] at hd'
      calc
        ‖K h z‖ = ‖(K h z - K 0 z) + K 0 z‖ := by rw [sub_add_cancel]
        _ ≤ ‖K h z - K 0 z‖ + ‖K 0 z‖ := norm_add_le _ _
        _ ≤ 2 * ‖K 0 z‖ := by linarith
    obtain ⟨U, _, hr⟩ := (D.of_norm_le_const_mul (hK h) (by norm_num : (0 : ℝ) ≤ 2) H).operator
    exact ⟨U,hr⟩
  let T (h : ℝ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
    if hh : |h| ≤ δ/2 then (he h hh).choose else 0
  have hRep (h : ℝ) (hh : |h| ≤ δ/2) : CauchySquareKernelRep μ ν (K h) (T h) := by
    unfold T
    rw [dite_eq_left hh]
    exact (he h hh).choose_spec
  have h0 : |(0 : ℝ)| ≤ δ/2 := by rw [abs_zero]; positivity
  obtain ⟨U0,hU0,hrU0⟩ := D.operator
  have hnorm0 : ‖T 0‖ ≤ B := (hRep 0 h0).unique hrU0 ▸ hU0
  have hnorm (h : ℝ) (hh : |h| ≤ δ/2) : ‖T h - T 0‖ ≤ (2*|h|/δ) * B := by
    obtain ⟨V,hV,hrV⟩ := (D.of_norm_le_const_mul ((hK h).sub (hK 0))
      (by positivity : 0 ≤ 2*|h|/δ) (hdiff h hh)).operator
    rwa [cauchySquareKernelRep_sub_eq (hRep h hh) (hRep 0 h0) hrV]
  refine ⟨T,hnorm0,hRep,hnorm,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hevent : ∀ᶠ h : ℝ in 𝓝 0, |h| < δ/2 :=
    Metric.eventually_nhds_iff.2 ⟨δ/2, by positivity, fun h hh => by
      rwa [Real.dist_0_eq_abs] at hh⟩
  have hcont : Continuous (fun h : ℝ => (2*|h|/δ)*B) :=
    ((continuous_const.mul continuous_abs).div_const _).mul_const _
  have ht : Tendsto (fun h : ℝ => (2*|h|/δ)*B) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_div, zero_mul] using hcont.tendsto 0
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hevent.mono fun h hh => hnorm h hh.le) ht

/-- The existing zero-extended kernel, evaluated at the displaced target. -/
def cauchySeparatedShiftKernel (S R : Set ℝ) (γ η n w : ℝ → ℂ)
    (σ : ℂ) (h : ℝ) : ℝ × ℝ → ℂ :=
  cauchySeparatedKernel S R (fun s => γ s + (h : ℂ)*n s) η w σ

@[simp] theorem cauchySeparatedShiftKernel_zero
    (S R : Set ℝ) (γ η n w : ℝ → ℂ) (σ : ℂ) :
    cauchySeparatedShiftKernel S R γ η n w σ 0 = cauchySeparatedKernel S R γ η w σ := by
  simp only [cauchySeparatedShiftKernel, Complex.ofReal_zero, zero_mul, add_zero]

theorem cauchySeparatedShiftKernel_measurable {S R : Set ℝ}
    (hS : MeasurableSet S) (hR : MeasurableSet R) {γ η n w : ℝ → ℂ}
    (hγ : ContinuousOn γ S) (hη : ContinuousOn η R) (hW : ContinuousOn w R)
    (hn : Measurable n) (σ : ℂ) (h : ℝ) : Measurable (cauchySeparatedShiftKernel S R γ η n w σ h) := by
  classical
  let γ' := S.piecewise γ (fun _ => 0)
  let η' := R.piecewise η (fun _ => 0)
  let w' := R.piecewise w (fun _ => 0)
  have hγ' : Measurable γ' := hγ.measurable_piecewise continuousOn_const hS
  have hη' : Measurable η' := hη.measurable_piecewise continuousOn_const hR
  have hw' : Measurable w' := hW.measurable_piecewise continuousOn_const hR
  have hden : Measurable (fun z : ℝ × ℝ => η' z.2 - (γ' z.1 + (h : ℂ) * n z.1)) :=
    (hη'.comp measurable_snd).sub ((hγ'.comp measurable_fst).add
      (measurable_const.mul (hn.comp measurable_fst)))
  have hk := (measurable_const (a := cauchyArcCauchyScale σ)).mul
    ((hw'.comp measurable_snd).div hden)
  have he : cauchySeparatedShiftKernel S R γ η n w σ h =
      (S ×ˢ R).indicator (fun z =>
        cauchyArcCauchyScale σ * (w' z.2 / (η' z.2 - (γ' z.1 + (h : ℂ) * n z.1)))) := by
    funext z
    unfold cauchySeparatedShiftKernel cauchySeparatedKernel
    by_cases hz : z ∈ S ×ˢ R
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      simp only [γ', η', w', piecewise_eq_of_mem _ _ _ hz.1, piecewise_eq_of_mem _ _ _ hz.2]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [he]
  exact hk.indicator (hS.prod hR)

/-- A positive unshifted gap controls the *relative* error in the actual
resolvent kernel. In particular the entire far-ray decay is retained. -/
theorem cauchySeparatedShiftKernel_difference
    {S R : Set ℝ} {γ η n w : ℝ → ℂ} {σ : ℂ} {δ h : ℝ}
    (hδ : 0 < δ) (hsep : ∀ s ∈ S, ∀ t ∈ R, δ ≤ ‖η t - γ s‖)
    (hn : ∀ s ∈ S, ‖n s‖ ≤ 1) (hh : |h| ≤ δ/2) (z : ℝ × ℝ) :
    ‖cauchySeparatedShiftKernel S R γ η n w σ h z -
      cauchySeparatedKernel S R γ η w σ z‖ ≤
      (2*|h|/δ) * ‖cauchySeparatedKernel S R γ η w σ z‖ := by
  by_cases hz : z ∈ S ×ˢ R
  · let a := η z.2 - γ z.1
    let b := (h : ℂ) * n z.1
    let W := cauchyArcCauchyScale σ * w z.2
    have ha : 0 < ‖a‖ := hδ.trans_le (hsep _ hz.1 _ hz.2)
    have hb : ‖b‖ ≤ |h| := by
      rw [show ‖b‖ = |h| * ‖n z.1‖ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hn _ hz.1) (abs_nonneg h)
    have hd := norm_sub_norm_le a (a-b)
    rw [show a - (a-b) = b by ring] at hd
    have hda : δ/2 ≤ ‖a-b‖ := by linarith [hsep _ hz.1 _ hz.2]
    have had : 0 < ‖a-b‖ := (half_pos hδ).trans_le hda
    have ha' := norm_pos_iff.mp ha
    have had' := norm_pos_iff.mp had
    simp only [cauchySeparatedShiftKernel, cauchySeparatedKernel, indicator_of_mem hz, ← mul_div_assoc]
    rw [show η z.2 - (γ z.1 + (h : ℂ) * n z.1) = a-b by dsimp [a,b]; ring]
    change ‖W/(a-b)-W/a‖ ≤ (2*|h|/δ)*‖W/a‖
    rw [show W/(a-b)-W/a = (b/(a-b))*(W/a) by field_simp [ha',had']; ring,
      norm_mul, norm_div]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ‖b‖ / ‖a-b‖ ≤ |h| / ‖a-b‖ := div_le_div_of_nonneg_right hb had.le
      _ ≤ |h| / (δ/2) := div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hδ) hda
      _ = 2*|h|/δ := by ring
  · simp only [cauchySeparatedShiftKernel, cauchySeparatedKernel, indicator_of_notMem hz,
      sub_self, norm_zero, mul_zero, le_rfl]


/-- Same physical row convention as the existing separated operators;
only the target coordinate changes. -/
def cauchySeparatedShiftPhysical (S R : Set ℝ) (γ η n w : ℝ → ℂ) (σ : ℂ)
    (h : ℝ) (f : CauchyArcL2) : ℝ → ℂ :=
  cauchySeparatedPhysicalApply S R (fun s => γ s + (h : ℂ)*n s) η w σ f

@[simp] theorem cauchySeparatedShiftPhysical_zero (S R : Set ℝ) (γ η n w : ℝ → ℂ)
    (σ : ℂ) (f : CauchyArcL2) :
    cauchySeparatedShiftPhysical S R γ η n w σ 0 f =
      cauchySeparatedPhysicalApply S R γ η w σ f := by
  simp only [cauchySeparatedShiftPhysical, Complex.ofReal_zero, zero_mul, add_zero]

theorem cauchySeparatedShiftKernel_integral_apply {S R : Set ℝ} (hR : MeasurableSet R)
    (γ η n w : ℝ → ℂ) (σ : ℂ) (h : ℝ) (f : CauchyArcL2) (s : ℝ) :
    (∫ t, cauchySeparatedShiftKernel S R γ η n w σ h (s,t) * f t) =
      cauchySeparatedShiftPhysical S R γ η n w σ h f s := by
  by_cases hs : s ∈ S
  · rw [cauchySeparatedShiftPhysical, cauchySeparatedPhysicalApply,
      indicator_of_mem hs, ← integral_indicator hR]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ R <;> simp [cauchySeparatedShiftKernel, cauchySeparatedKernel, hs, ht]
  · simp [cauchySeparatedShiftKernel, cauchySeparatedKernel, cauchySeparatedShiftPhysical,
      cauchySeparatedPhysicalApply, hs]

/-- The displaced physical family and its common unshifted trace on one
ordered pair of pieces. This certificate never asserts a zero-gap limit. -/
structure CauchySeparatedTraceData (S R : Set ℝ) (γ η n w : ℝ → ℂ)
    (σ : ℂ) (δ B : ℝ) (T : ℝ → CauchyArcOp) : Prop where
  bound_zero : ‖T 0‖ ≤ B
  physical : ∀ h, |h| ≤ δ/2 → ∀ f : CauchyArcL2,
    (∀ᵐ s ∂volume, Integrable (fun t => cauchySeparatedShiftKernel S R γ η n w σ h (s,t) * f t)
      volume) ∧ (T h f : ℝ → ℂ) =ᵐ[volume] cauchySeparatedShiftPhysical S R γ η n w σ h f
  difference_le : ∀ h, |h| ≤ δ/2 → ‖T h - T 0‖ ≤ (2*|h|/δ) * B
  operator_limit : Tendsto T (𝓝 0) (𝓝 (T 0))

/-- Strong convergence on either sign follows from the same operator-norm
limit. The parameter filter may be either one-sided filter at zero. -/
theorem CauchySeparatedTraceData.strongLimit
    {S R : Set ℝ} {γ η n w : ℝ → ℂ} {σ : ℂ} {δ B : ℝ} {T : ℝ → CauchyArcOp}
    (D : CauchySeparatedTraceData S R γ η n w σ δ B T)
    {l : Filter ℝ} (hl : l ≤ 𝓝 0) (f : CauchyArcL2) :
    Tendsto (fun h => T h f) l (𝓝 (T 0 f)) := by
  have H := (((ContinuousLinearMap.apply ℂ CauchyArcL2) f).continuous.tendsto (T 0)).comp
    (D.operator_limit.mono_left hl)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using H

theorem cauchySeparatedShift_operator_limit {S R : Set ℝ}
    (hS : MeasurableSet S) (hR : MeasurableSet R) {γ η n w : ℝ → ℂ} {σ : ℂ} {δ B : ℝ}
    (hγ : ContinuousOn γ S) (hη : ContinuousOn η R) (hW : ContinuousOn w R)
    (hδ : 0 < δ) (hsep : ∀ s ∈ S, ∀ t ∈ R, δ ≤ ‖η t - γ s‖)
    (hnmeas : Measurable n) (hn : ∀ s ∈ S, ‖n s‖ ≤ 1)
    (D : CauchySquareKernelEnergy volume volume (cauchySeparatedKernel S R γ η w σ) B) :
    ∃ T : ℝ → CauchyArcOp, CauchySeparatedTraceData S R γ η n w σ δ B T := by
  let K := cauchySeparatedShiftKernel S R γ η n w σ
  have hD : CauchySquareKernelEnergy volume volume (K 0) B := by
    simpa only [K, cauchySeparatedShiftKernel_zero] using D
  obtain ⟨T,hn0,hrep,hdiff,hlim⟩ :=
    cauchySquareKernel_operator_family hδ K
      (cauchySeparatedShiftKernel_measurable hS hR hγ hη hW hnmeas σ)
      hD (fun h hh z => by
        simpa only [K, cauchySeparatedShiftKernel_zero] using
          cauchySeparatedShiftKernel_difference (w := w) (σ := σ) hδ hsep hn hh z)
  refine ⟨T,hn0,fun h hh f => ⟨(hrep h hh f).1, (hrep h hh f).2.trans ?_⟩,hdiff,hlim⟩
  exact ae_of_all _ (cauchySeparatedShiftKernel_integral_apply hR γ η n w σ h f)

/-- Where both source speeds and orientations are unit, only the distance
determines the modulus of the zero-extended kernel. -/
private theorem cauchySeparatedTrace_norm_on {S R : Set ℝ}
    {γ η w : ℝ → ℂ} {σ : ℂ} {s t : ℝ} (hσ : ‖σ‖ = 1)
    (hz : (s,t) ∈ S ×ˢ R) (hw : ‖w t‖ = 1) :
    ‖cauchySeparatedKernel S R γ η w σ (s,t)‖ = (2*Real.pi)⁻¹ * ‖η t - γ s‖⁻¹ := by
  rw [cauchySeparatedKernel, indicator_of_mem hz, norm_mul, norm_div, hw, one_div,
    cauchyArcCauchyScale, norm_div, hσ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*Real.pi), one_div]

/-- Reversing the source and target does not change the total energy when
the new source speeds and orientations are also unit. This is symmetry of
the modulus; it does not assert equality or adjointness of the kernels. -/
theorem cauchySeparatedTrace_energy_swap {S R : Set ℝ}
    {γ η v w : ℝ → ℂ} {σ τ : ℂ} {B : ℝ}
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hv : ∀ s ∈ S, ‖v s‖ = 1) (hw : ∀ t ∈ R, ‖w t‖ = 1)
    (hJ : Measurable (cauchySeparatedKernel R S η γ v τ))
    (D : CauchySquareKernelEnergy volume volume (cauchySeparatedKernel S R γ η w σ) B) :
    CauchySquareKernelEnergy volume volume (cauchySeparatedKernel R S η γ v τ) B := by
  have he (z : ℝ × ℝ) : ‖cauchySeparatedKernel R S η γ v τ z‖ =
      ‖cauchySeparatedKernel S R γ η w σ z.swap‖ := by
    rcases z with ⟨t,s⟩
    by_cases hz : (t,s) ∈ R ×ˢ S
    · have hzs : (s,t) ∈ S ×ˢ R := ⟨hz.2,hz.1⟩
      change ‖cauchySeparatedKernel R S η γ v τ (t,s)‖ =
        ‖cauchySeparatedKernel S R γ η w σ (s,t)‖
      rw [cauchySeparatedTrace_norm_on hτ hz (hv _ hz.2),
        cauchySeparatedTrace_norm_on hσ hzs (hw _ hz.1), norm_sub_rev]
    · have hzs : (s,t) ∉ S ×ˢ R := fun h => hz ⟨h.2,h.1⟩
      simp only [Prod.swap, cauchySeparatedKernel, indicator_of_notMem hz, indicator_of_notMem hzs]
  refine ⟨hJ,D.integrable_sq.swap.congr (ae_of_all _ fun z => congrArg (fun x : ℝ => x^2) (he z).symm), D.bound_nonneg, ?_⟩
  simp_rw [he]
  rw [integral_prod_swap (fun z => ‖cauchySeparatedKernel S R γ η w σ z‖^2)]
  exact D.integral_le


/-- Both finite intervals yield a rectangle of measure L*M; on it the
existing normalized kernel is bounded by the reciprocal gap. -/
theorem cauchySeparatedTrace_finite_arc_energy
    {γ η v w : ℝ → ℂ} {σ : ℂ} {L M δ : ℝ} (hσ : ‖σ‖ = 1)
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    (hδ : 0 < δ) (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, δ ≤ ‖η t - γ s‖) :
    CauchySquareKernelEnergy volume volume (cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ)
      (√(L*M)/(2*Real.pi*δ)) := by
  let c := (2*Real.pi*δ)⁻¹
  let P := Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) M
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let K := cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ
  have hm : Measurable K := by
    simpa only [K, cauchySeparatedShiftKernel_zero] using
      cauchySeparatedShiftKernel_measurable measurableSet_Icc measurableSet_Icc
        A.continuousOn B.continuousOn B.tangent_continuous
        (measurable_const (a := (0 : ℂ))) σ 0
  have hP : MeasurableSet P := measurableSet_Icc.prod measurableSet_Icc
  have hvol : μ P = ENNReal.ofReal L * ENNReal.ofReal M := by
    rw [show μ P = _ from Measure.prod_prod _ _, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero]
  let Q : ℝ × ℝ → ℝ := P.indicator (fun _ => c^2)
  have hQ : Integrable Q μ :=
    (integrable_indicator_iff hP).2
      (integrableOn_const (by rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hB (z : ℝ × ℝ) : ‖K z‖^2 ≤ Q z := by
    rcases z with ⟨s,t⟩
    by_cases hz : (s,t) ∈ P
    · change ‖K (s,t)‖^2 ≤ P.indicator _ (s,t)
      rw [indicator_of_mem hz]
      apply pow_le_pow_left₀ (norm_nonneg _)
      change ‖cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ (s,t)‖ ≤ c
      rw [cauchySeparatedTrace_norm_on hσ hz (B.tangent_unit t hz.2)]
      dsimp only [c]
      rw [mul_inv (2*Real.pi) δ]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ (hsep s hz.1 t hz.2)) (by positivity)
    · have hz' : (s,t) ∉ Icc 0 L ×ˢ Icc 0 M := hz
      simp only [K, Q, cauchySeparatedKernel, indicator_of_notMem hz, indicator_of_notMem hz',
        norm_zero, zero_pow (by decide : 2 ≠ 0), le_rfl]
  have hKi : Integrable (fun z => ‖K z‖^2) μ := hQ.mono'
    (hm.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖K z‖)]; exact hB z)
  refine ⟨hm,hKi,by positivity,(integral_mono hKi hQ hB).trans_eq ?_⟩
  change (∫ z, P.indicator (fun _ => c^2) z ∂μ) = _
  rw [integral_indicator hP, setIntegral_const, Measure.real, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal A.length_nonneg, ENNReal.toReal_ofReal B.length_nonneg, smul_eq_mul,
    div_pow, Real.sq_sqrt (mul_nonneg A.length_nonneg B.length_nonneg)]
  simp only [c, inv_pow, div_eq_mul_inv]

/-- Globally displaced norm limits for two separated finite arcs, with
independent orientation factors and measurable target fields in both orders. -/
theorem cauchySeparatedTrace_finite_arcs_both
    {γ η v w n m : ℝ → ℂ} {σ τ : ℂ} {L M δ : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) (hδ : 0 < δ)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, δ ≤ ‖η t - γ s‖)
    (hnmeas : Measurable n) (hmmeas : Measurable m)
    (hn : ∀ s ∈ Icc 0 L, ‖n s‖ ≤ 1) (hm : ∀ t ∈ Icc 0 M, ‖m t‖ ≤ 1) :
    ∃ T U : ℝ → CauchyArcOp,
      CauchySeparatedTraceData (Icc 0 L) (Icc 0 M) γ η n w σ δ
        (√(L*M)/(2*Real.pi*δ)) T ∧
      CauchySeparatedTraceData (Icc 0 M) (Icc 0 L) η γ m v τ δ
        (√(L*M)/(2*Real.pi*δ)) U := by
  have hsep' (s : ℝ) (hs : s ∈ Icc 0 M) (t : ℝ) (ht : t ∈ Icc 0 L) :
      δ ≤ ‖γ t - η s‖ := by rw [norm_sub_rev]; exact hsep t ht s hs
  have forward := cauchySeparatedTrace_finite_arc_energy hσ A B hδ hsep
  have reverse := cauchySeparatedTrace_finite_arc_energy hτ B A hδ hsep'
  rw [mul_comm M L] at reverse
  obtain ⟨T,hT⟩ := cauchySeparatedShift_operator_limit measurableSet_Icc measurableSet_Icc
    A.continuousOn B.continuousOn B.tangent_continuous hδ hsep hnmeas hn forward
  obtain ⟨U,hU⟩ := cauchySeparatedShift_operator_limit measurableSet_Icc measurableSet_Icc
    B.continuousOn A.continuousOn A.tangent_continuous hδ hsep' hmmeas hm reverse
  exact ⟨T,U,hT,hU⟩

/-- A compact arc and any separated measurable part of an affine line
(including either ray) have the same quantitative physical boundary norm
in both orders. The gap is only checked on the actual source/target pair,
not on the rest of the line. -/
theorem cauchySeparatedTrace_finite_line_both
    {γ v n m : ℝ → ℂ} {L δ : ℝ} (A : CauchyFiniteArcData γ v L) (hδ : 0 < δ)
    {R : Set ℝ} (hR : MeasurableSet R) {o d σ τ : ℂ} (hd : ‖d‖ = 1)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ R, δ ≤ ‖cauchySeparatedLine o d t - γ s‖)
    (hnmeas : Measurable n) (hmmeas : Measurable m)
    (hn : ∀ s ∈ Icc 0 L, ‖n s‖ ≤ 1) (hm : ∀ t ∈ R, ‖m t‖ ≤ 1) :
    ∃ T U : ℝ → CauchyArcOp,
      CauchySeparatedTraceData (Icc 0 L) R γ (cauchySeparatedLine o d) n (fun _ => d) σ δ
        (√(4*L/δ)/(2*Real.pi)) T ∧
      CauchySeparatedTraceData R (Icc 0 L) (cauchySeparatedLine o d) γ m v τ δ
        (√(4*L/δ)/(2*Real.pi)) U := by
  have hline : Continuous (cauchySeparatedLine o d) := by
    unfold cauchySeparatedLine
    fun_prop
  have hsep' (s : ℝ) (hs : s ∈ R) (t : ℝ) (ht : t ∈ Icc 0 L) :
      δ ≤ ‖γ t - cauchySeparatedLine o d s‖ := by rw [norm_sub_rev]; exact hsep t ht s hs
  obtain ⟨hK,hI,hQ⟩ := separatedFiniteLine_product_sq A hδ hR hd hσ hsep
  have forward : CauchySquareKernelEnergy volume volume
      (cauchySeparatedKernel (Icc 0 L) R γ (cauchySeparatedLine o d) (fun _ => d) σ)
        (√(4*L/δ)/(2*Real.pi)) := by
    refine ⟨hK,hI,by positivity,hQ.trans_eq ?_⟩
    have hlen : 0 ≤ 4*L/δ := div_nonneg (mul_nonneg (by norm_num) A.length_nonneg) hδ.le
    rw [div_pow, Real.sq_sqrt hlen, inv_pow]
    simp only [div_eq_mul_inv]
    ring
  have hj : Measurable (cauchySeparatedKernel R (Icc 0 L) (cauchySeparatedLine o d) γ v τ) := by
    simpa only [cauchySeparatedShiftKernel_zero] using
      cauchySeparatedShiftKernel_measurable hR measurableSet_Icc hline.continuousOn
        A.continuousOn A.tangent_continuous hmmeas τ 0
  have reverse := cauchySeparatedTrace_energy_swap hσ hτ A.tangent_unit (fun _ _ => hd) hj forward
  obtain ⟨T,hT⟩ := cauchySeparatedShift_operator_limit measurableSet_Icc hR
    A.continuousOn hline.continuousOn continuousOn_const hδ hsep hnmeas hn forward
  obtain ⟨U,hU⟩ := cauchySeparatedShift_operator_limit hR measurableSet_Icc
    hline.continuousOn A.continuousOn A.tangent_continuous hδ hsep' hmmeas hm reverse
  exact ⟨T,U,hT,hU⟩


/-- Both one-sided physical limits on each L² input are the same. -/
theorem CauchySeparatedTraceData.strongLimit_both
    {S R : Set ℝ} {γ η n w : ℝ → ℂ} {σ : ℂ} {δ B : ℝ} {T : ℝ → CauchyArcOp}
    (D : CauchySeparatedTraceData S R γ η n w σ δ B T) (f : CauchyArcL2) :
    Tendsto (fun h => T h f) (𝓝[>] (0 : ℝ)) (𝓝 (T 0 f)) ∧
    Tendsto (fun h => T h f) (𝓝[<] (0 : ℝ)) (𝓝 (T 0 f)) :=
  ⟨D.strongLimit nhdsWithin_le_nhds f, D.strongLimit nhdsWithin_le_nhds f⟩

/-- Compatibility with any previously verified undisplaced physical
operator, regardless of how its L² construction selected representatives. -/
theorem CauchySeparatedTraceData.boundary_eq_of_physical
    {S R : Set ℝ} {γ η n w : ℝ → ℂ} {σ : ℂ} {δ B : ℝ} {T : ℝ → CauchyArcOp}
    (D : CauchySeparatedTraceData S R γ η n w σ δ B T) (hδ : 0 ≤ δ)
    {U : CauchyArcOp} (hU : ∀ f : CauchyArcL2, (U f : ℝ → ℂ) =ᵐ[volume]
      cauchySeparatedPhysicalApply S R γ η w σ f) : T 0 = U := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have he : |(0 : ℝ)| ≤ δ/2 := by rw [abs_zero]; positivity
  have hr := (D.physical 0 he f).2
  rw [cauchySeparatedShiftPhysical_zero] at hr
  exact hr.trans (hU f).symm

end Nuttall.DeficitI
