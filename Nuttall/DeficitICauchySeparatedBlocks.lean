import Nuttall.DeficitICauchyTouchingArcOperator
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set Filter
open scoped ENNReal

private theorem separatedLp_norm_eq_sqrt {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖ = √(∫ t, ‖f t‖ ^ 2 ∂μ) := by
  rw [Lp.norm_def]
  change lpNorm (fun t => f t) 2 μ = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable f)]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_two]

private theorem separatedLp_row_sq {μ : Measure ℝ} {K : ℝ × ℝ → ℂ}
    (hK : Measurable K) (s : ℝ) (hrow : Integrable (fun t => ‖K (s,t)‖^2) μ)
    (f : Lp ℂ 2 μ) :
    Integrable (fun t => K (s,t) * f t) μ ∧
      ‖∫ t, K (s,t) * f t ∂μ‖^2 ≤ (∫ t, ‖K (s,t)‖^2 ∂μ) * ‖f‖^2 := by
  have hr : MemLp (fun t => K (s,t)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hrow
  refine ⟨hr.integrable_mul (Lp.memLp f), ?_⟩
  have HH := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    Real.HolderConjugate.two_two (f := fun t => K (s,t)) (g := fun t => f t)
    (by simpa using hr) (by simpa using Lp.memLp f)
  have HI : ‖∫ t, K (s,t) * f t ∂μ‖ ≤ √(∫ t, ‖K (s,t)‖^2 ∂μ) * ‖f‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [separatedLp_norm_eq_sqrt f]
    simpa only [norm_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] using HH
  exact (pow_le_pow_left₀ (norm_nonneg _) HI 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))])

/-- On separated blocks the squared kernel is integrable. This adapter
constructs the actual L² map and bounds it by the square root of the
product integral. Do not apply it to a singular self or touching block. -/
theorem cauchySquareKernel_operator {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {K : ℝ × ℝ → ℂ} (hK : Measurable K)
    (hSq : Integrable (fun z => ‖K z‖ ^ 2) (μ.prod ν)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : (∫ z, ‖K z‖^2 ∂(μ.prod ν)) ≤ C) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, ‖T‖ ≤ √C ∧
      ∀ f, (∀ᵐ s ∂μ, Integrable (fun t => K (s,t) * f t) ν) ∧
        (T f : ℝ → ℂ) =ᵐ[μ] fun s => ∫ t, K (s,t) * f t ∂ν := by
  let V := Lp ℂ 2 ν
  let W := Lp ℂ 2 μ
  let A (f : V) (s : ℝ) : ℂ := ∫ t, K (s,t) * f t ∂ν
  let B (f : V) (s : ℝ) : ℝ := (∫ t, ‖K (s,t)‖^2 ∂ν) * ‖f‖^2
  have hm (f : V) : StronglyMeasurable (A f) :=
    (hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  have hB (f : V) : Integrable (B f) μ := hSq.integral_prod_left.mul_const _
  have hh (f : V) : ∀ᵐ s ∂μ, Integrable (fun t => K (s,t) * f t) ν ∧
      ‖A f s‖^2 ≤ B f s := hSq.prod_right_ae.mono fun s hs => separatedLp_row_sq hK s hs f
  have hAsq (f : V) : Integrable (fun s => ‖A f s‖^2) μ := by
    refine (hB f).mono' ((hm f).measurable.norm.pow_const _).aestronglyMeasurable ?_
    exact (hh f).mono fun _ hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hs.2
  have hAlp (f : V) : MemLp (A f) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hm f).aestronglyMeasurable).2 (hAsq f)
  let F (f : V) : W := (hAlp f).toLp (A f)
  have hF (f : V) : (F f : ℝ → ℂ) =ᵐ[μ] A f := (hAlp f).coeFn_toLp
  let M : V →ₗ[ℂ] W :=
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
        change (∫ t, K (s,t) * (f+g) t ∂ν) =
          (∫ t, K (s,t) * f t ∂ν) + (∫ t, K (s,t) * g t ∂ν)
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
        change (∫ t, K (s,t) * (c • f) t ∂ν) = c * (∫ t, K (s,t) * f t ∂ν)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with t ht
        change (c • f) t = c * f t at ht
        rw [ht]
        ring }
  have hnorm (f : V) : ‖M f‖ ≤ √C * ‖f‖ := by
    change ‖F f‖ ≤ _
    rw [separatedLp_norm_eq_sqrt (F f)]
    have hI : (∫ s, ‖F f s‖^2 ∂μ) = ∫ s, ‖A f s‖^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF f] with s hs
      rw [hs]
    rw [hI]
    calc
      _ ≤ √(∫ s, B f s ∂μ) :=
        Real.sqrt_le_sqrt (integral_mono_ae (hAsq f) (hB f) ((hh f).mono fun _ h => h.2))
      _ = √((∫ z, ‖K z‖^2 ∂(μ.prod ν))*‖f‖^2) := by
        dsimp only [B]
        rw [integral_mul_const, ← integral_prod _ hSq]
      _ ≤ √(C*‖f‖^2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))
      _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨M.mkContinuous _ hnorm, M.mkContinuous_norm_le (Real.sqrt_nonneg _) hnorm,
    fun f => ⟨(hh f).mono fun _ h => h.1, hF f⟩⟩

/-- Product square-integrability by a bounded squared row mass and
vanishing outside a finite target interval. -/
private theorem separatedSquareKernel_finiteTarget
    {K : ℝ × ℝ → ℂ} (hK : Measurable K) {L C : ℝ} (hL : 0 ≤ L)
    (hout : ∀ s ∉ Icc 0 L, ∀ t, K (s,t) = 0)
    (hrow : ∀ s, Integrable (fun t => ‖K (s,t)‖^2) volume ∧
      (∫ t, ‖K (s,t)‖^2) ≤ C) :
    Integrable (fun z => ‖K z‖^2) ((volume : Measure ℝ).prod volume) ∧
      (∫ z, ‖K z‖^2 ∂((volume : Measure ℝ).prod volume)) ≤ C*L := by
  let B : ℝ → ℝ := (Icc 0 L).indicator (fun _ => C)
  have hB : Integrable B volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hBi : (∫ s, B s) = C*L := by
    change (∫ s, (Icc 0 L).indicator (fun _ => C) s) = _
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le hL, sub_zero, smul_eq_mul, mul_comm]
  have hpt (s : ℝ) : (∫ t, ‖K (s,t)‖^2) ≤ B s := by
    by_cases hs : s ∈ Icc 0 L
    · simpa only [B, indicator_of_mem hs] using (hrow s).2
    · simp [B, hs, hout s hs]
  have hMe : Measurable (fun z => ‖K z‖^2) := hK.norm.pow_const _
  have hOuter : Integrable (fun s => ∫ t, ‖K (s,t)‖^2) volume := by
    refine hB.mono' hMe.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact hpt s
  have habs (s t : ℝ) : |‖K (s,t)‖^2| = ‖K (s,t)‖^2 := abs_of_nonneg (sq_nonneg _)
  have hI : Integrable (fun z => ‖K z‖^2) ((volume : Measure ℝ).prod volume) :=
    (integrable_prod_iff hMe.aestronglyMeasurable).2
      ⟨ae_of_all _ fun s => (hrow s).1, by
        simpa only [Real.norm_eq_abs, habs] using hOuter⟩
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI, ← hBi]
  exact integral_mono hOuter hB hpt

/-- On the common full-line L² space, use zero extension in both the
source and the target. -/
def cauchySeparatedKernel
    (S R : Set ℝ) (γ η w : ℝ → ℂ) (σ : ℂ) (x : ℝ × ℝ) : ℂ :=
  (S ×ˢ R).indicator (fun z =>
    cauchyArcCauchyScale σ * (w z.2 / (η z.2 - γ z.1))) x

def cauchySeparatedPhysicalApply
    (S R : Set ℝ) (γ η w : ℝ → ℂ) (σ : ℂ) (f : CauchyArcL2) : ℝ → ℂ :=
  S.indicator (fun s => ∫ t in R, (cauchyArcCauchyScale σ * (w t / (η t - γ s))) * f t)

private theorem cauchySeparatedKernel_measurable
    {S R : Set ℝ} (hS : MeasurableSet S) (hR : MeasurableSet R) {γ η w : ℝ → ℂ}
    (hγ : ContinuousOn γ S) (hη : ContinuousOn η R) (hw : ContinuousOn w R)
    (hne : ∀ s ∈ S, ∀ t ∈ R, η t - γ s ≠ 0) (σ : ℂ) :
    Measurable (cauchySeparatedKernel S R γ η w σ) := by
  classical
  have hfs : MapsTo Prod.fst (S ×ˢ R) S := fun _ hz => hz.1
  have hsn : MapsTo Prod.snd (S ×ˢ R) R := fun _ hz => hz.2
  have hc : ContinuousOn (fun z : ℝ × ℝ => η z.2 - γ z.1) (S ×ˢ R) :=
    (hη.comp continuous_snd.continuousOn hsn).sub (hγ.comp continuous_fst.continuousOn hfs)
  have hd : ContinuousOn
      (fun z : ℝ × ℝ => cauchyArcCauchyScale σ * (w z.2 / (η z.2 - γ z.1))) (S ×ˢ R) := by
    simpa only [Pi.mul_def, Pi.div_def, Function.comp_def] using
      (continuousOn_const (c := cauchyArcCauchyScale σ)).mul
        ((hw.comp continuous_snd.continuousOn hsn).div hc
          (fun z hz => hne z.1 hz.1 z.2 hz.2))
  have h := hd.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) (hS.prod hR)
  have he : cauchySeparatedKernel S R γ η w σ =
      (S ×ˢ R).piecewise (fun z => cauchyArcCauchyScale σ * (w z.2 / (η z.2 - γ z.1)))
        (fun _ => 0) := by
    funext z
    unfold cauchySeparatedKernel
    by_cases hz : z ∈ S ×ˢ R
    · rw [indicator_of_mem hz, piecewise_eq_of_mem _ _ _ hz]
    · rw [indicator_of_notMem hz, piecewise_eq_of_notMem _ _ _ hz]
  rwa [he]

private theorem separatedNorm_scale {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ‖cauchyArcCauchyScale σ‖ = (2 * Real.pi)⁻¹ := by
  rw [cauchyArcCauchyScale, norm_div, hσ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi), one_div]

private theorem separatedKernel_norm {S R : Set ℝ} {γ η w : ℝ → ℂ} {σ : ℂ}
    (hσ : ‖σ‖ = 1) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ R) (hw : ‖w t‖ = 1) :
    ‖cauchySeparatedKernel S R γ η w σ (s,t)‖ =
      (2 * Real.pi)⁻¹ * ‖η t - γ s‖⁻¹ := by
  rw [cauchySeparatedKernel, indicator_of_mem (show (s,t) ∈ S ×ˢ R from ⟨hs,ht⟩),
    norm_mul, separatedNorm_scale hσ, norm_div, hw, one_div]

private theorem separatedKernel_integral_apply
    {S R : Set ℝ} (hR : MeasurableSet R) (γ η w : ℝ → ℂ) (σ : ℂ) (f : CauchyArcL2) (s : ℝ) :
    (∫ t, cauchySeparatedKernel S R γ η w σ (s,t) * f t) =
      cauchySeparatedPhysicalApply S R γ η w σ f s := by
  by_cases hs : s ∈ S
  · rw [cauchySeparatedPhysicalApply, indicator_of_mem hs, ← integral_indicator hR]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases ht : t ∈ R <;> simp [cauchySeparatedKernel, hs, ht]
  · simp [cauchySeparatedKernel, cauchySeparatedPhysicalApply, hs]

private theorem separatedKernel_operator
    {S R : Set ℝ} (hR : MeasurableSet R) {γ η w : ℝ → ℂ} {σ : ℂ}
    (hK : Measurable (cauchySeparatedKernel S R γ η w σ))
    (hI : Integrable (fun z => ‖cauchySeparatedKernel S R γ η w σ z‖^2) ((volume : Measure ℝ).prod volume))
    {C : ℝ} (hC : 0 ≤ C)
    (hB : (∫ z, ‖cauchySeparatedKernel S R γ η w σ z‖^2 ∂((volume : Measure ℝ).prod volume)) ≤ C) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ √C ∧ ∀ f,
      (∀ᵐ s ∂volume, Integrable (fun t => cauchySeparatedKernel S R γ η w σ (s,t) * f t) volume) ∧
      (T f : ℝ → ℂ) =ᵐ[volume] cauchySeparatedPhysicalApply S R γ η w σ f := by
  obtain ⟨T, hn, hrep⟩ := cauchySquareKernel_operator hK hI hC hB
  exact ⟨T, hn, fun f => ⟨(hrep f).1, (hrep f).2.trans
    (ae_of_all _ (separatedKernel_integral_apply hR γ η w σ f))⟩⟩

/-- Actual normalized Cauchy block between two separated compact arcs.
The kernel is Hilbert–Schmidt only because the pieces are separated. -/
theorem cauchySeparated_finite_arcs
    {γ η v w : ℝ → ℂ} {σ : ℂ} (hσ : ‖σ‖ = 1) {L M δ : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M) (hδ : 0 < δ)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, δ ≤ ‖η t - γ s‖) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ √(L*M)/(2*Real.pi*δ) ∧ ∀ f,
      (T f : ℝ → ℂ) =ᵐ[volume] cauchySeparatedPhysicalApply (Icc 0 L) (Icc 0 M) γ η w σ f := by
  let K := cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ
  let c := (2*Real.pi*δ)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK : Measurable K := cauchySeparatedKernel_measurable measurableSet_Icc measurableSet_Icc
    A.continuousOn B.continuousOn B.tangent_continuous
    (fun s hs t ht => norm_pos_iff.mp (hδ.trans_le (hsep s hs t ht))) σ
  have hout (s : ℝ) (hs : s ∉ Icc 0 L) (t : ℝ) : K (s,t) = 0 := by
    have hz : (s,t) ∉ Icc 0 L ×ˢ Icc 0 M := fun hz => hs hz.1
    exact indicator_of_notMem hz _
  have hrow (s : ℝ) : Integrable (fun t => ‖K (s,t)‖^2) volume ∧
      (∫ t, ‖K (s,t)‖^2) ≤ c^2*M := by
    let V : ℝ → ℝ := (Icc 0 M).indicator (fun _ => c^2)
    have hV : Integrable V volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    have hpt (t : ℝ) : ‖K (s,t)‖^2 ≤ V t := by
      by_cases ht : t ∈ Icc 0 M
      · change ‖K (s,t)‖^2 ≤ (Icc 0 M).indicator (fun _ => c^2) t
        rw [indicator_of_mem ht]
        by_cases hs : s ∈ Icc 0 L
        · apply pow_le_pow_left₀ (norm_nonneg _)
          change ‖cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ (s,t)‖ ≤ c
          rw [separatedKernel_norm hσ hs ht (B.tangent_unit t ht)]
          dsimp only [c]
          rw [mul_inv (2*Real.pi) δ]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ (hsep s hs t ht))
            (inv_nonneg.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le))
        · simpa only [hout s hs, norm_zero, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg c
      · have hz : (s,t) ∉ Icc 0 L ×ˢ Icc 0 M := fun hz => ht hz.2
        simp only [V, K, cauchySeparatedKernel, indicator_of_notMem hz, indicator_of_notMem ht,
          norm_zero, zero_pow (by decide : 2 ≠ 0), le_rfl]
    have hme : Measurable (fun t => ‖K (s,t)‖^2) :=
      (hK.comp (measurable_const.prodMk measurable_id)).norm.pow_const _
    have hi : Integrable (fun t => ‖K (s,t)‖^2) volume := by
      refine hV.mono' hme.aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt t
    refine ⟨hi, (integral_mono hi hV hpt).trans_eq ?_⟩
    change (∫ t, (Icc 0 M).indicator (fun _ => c^2) t) = _
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le B.length_nonneg, sub_zero, smul_eq_mul, mul_comm]
  obtain ⟨hI, hBudget⟩ := separatedSquareKernel_finiteTarget hK A.length_nonneg hout hrow
  have hnon := mul_nonneg (mul_nonneg (sq_nonneg c) B.length_nonneg) A.length_nonneg
  obtain ⟨T, hn, hrep⟩ := separatedKernel_operator measurableSet_Icc hK hI hnon hBudget
  refine ⟨T, hn.trans_eq ?_, fun f => (hrep f).2⟩
  rw [show c^2 * M * L = c^2*(L*M) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc, div_eq_mul_inv, mul_comm]

private def separatedCentral (δ : ℝ) : ℝ → ℝ :=
  (Icc (-δ) δ).indicator (fun _ => (δ^2)⁻¹)

private def separatedTail (δ : ℝ) : ℝ → ℝ :=
  (Ioi δ).indicator (fun u => (u^2)⁻¹)

/-- Square majorant for the separated line kernel: constant in the
central height window and inverse-square on both tails. -/
def cauchySeparatedAffineEnvelope (δ u : ℝ) : ℝ :=
  separatedCentral δ u + separatedTail δ u + separatedTail δ (-u)

theorem cauchySeparatedAffineEnvelope_nonneg (δ u : ℝ) :
    0 ≤ cauchySeparatedAffineEnvelope δ u := by
  have hc : 0 ≤ separatedCentral δ u :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) _
  have ht (x : ℝ) : 0 ≤ separatedTail δ x :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) _
  exact add_nonneg (add_nonneg hc (ht u)) (ht (-u))

/-- The window has mass 2/δ and the two inverse-square tails each
have mass 1/δ. In particular there is no need to enlarge 4 to 8. -/
theorem cauchySeparatedAffineEnvelope_integral {δ : ℝ} (hδ : 0 < δ) :
    Integrable (cauchySeparatedAffineEnvelope δ) volume ∧
      (∫ u, cauchySeparatedAffineEnvelope δ u) = 4/δ := by
  have hTail (u : ℝ) (hu : u ∈ Ioi δ) : u ^ (-2 : ℝ) = (u^2)⁻¹ := by
    rw [Real.rpow_neg (hδ.le.trans (mem_Ioi.mp hu).le), Real.rpow_two]
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ
  have ht : IntegrableOn (fun u : ℝ => (u^2)⁻¹) (Ioi δ) volume :=
    hi.congr_fun hTail measurableSet_Ioi
  have hti : (∫ u in Ioi δ, (u^2)⁻¹) = δ⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => (hTail u hu).symm),
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ]
    norm_num [Real.rpow_neg_one]
  have hC : Integrable (separatedCentral δ) volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hP : Integrable (separatedTail δ) volume := (integrable_indicator_iff measurableSet_Ioi).2 ht
  have hN : Integrable (fun u : ℝ => separatedTail δ (-u)) volume := by
    simpa only [neg_one_mul] using
      (integrable_comp_mul_left_iff (separatedTail δ) (R := (-1 : ℝ)) (by norm_num)).2 hP
  have hCi : (∫ u, separatedCentral δ u) = 2/δ := by
    unfold separatedCentral
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith only [hδ] : -δ ≤ δ), smul_eq_mul]
    field_simp [hδ.ne']
    ring
  have hPi : (∫ u, separatedTail δ u) = δ⁻¹ := by
    unfold separatedTail
    rw [integral_indicator measurableSet_Ioi, hti]
  have hNi : (∫ u : ℝ, separatedTail δ (-u)) = δ⁻¹ := by
    calc
      _ = ∫ u : ℝ, separatedTail δ ((-1 : ℝ) * u) := by simp only [neg_one_mul]
      _ = _ := by
        rw [Measure.integral_comp_mul_left, hPi]
        norm_num
  refine ⟨(hC.add hP).add hN, ?_⟩
  change (∫ u : ℝ, (separatedCentral δ + separatedTail δ) u + separatedTail δ (-u)) = _
  rw [integral_add (hC.add hP) hN]
  change (∫ u : ℝ, separatedCentral δ u + separatedTail δ u) +
    (∫ u : ℝ, separatedTail δ (-u)) = _
  rw [integral_add hC hP, hCi, hPi, hNi]
  ring

private theorem separatedEnvelope_shift {δ : ℝ} (hδ : 0 < δ) (d : ℝ) :
    Integrable (fun t => cauchySeparatedAffineEnvelope δ (t-d)) volume ∧
      (∫ t, cauchySeparatedAffineEnvelope δ (t-d)) = 4/δ := by
  have h := cauchySeparatedAffineEnvelope_integral hδ
  have hp := measurePreserving_add_right (volume : Measure ℝ) (-d)
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, sub_eq_add_neg] using
      (hp.integrable_comp h.1.aestronglyMeasurable).2 h.1
  · rw [show (∫ t, cauchySeparatedAffineEnvelope δ (t-d)) =
        ∫ u, cauchySeparatedAffineEnvelope δ u by
      simpa only [sub_eq_add_neg] using
        hp.integral_comp (MeasurableEquiv.addRight (-d)).measurableEmbedding
          (cauchySeparatedAffineEnvelope δ)]
    exact h.2

private theorem separatedEnvelope_sq_le_inv_sq {δ x d : ℝ}
    (hδ : 0 < δ) (hD : δ ≤ d) (hx : |x| ≤ d) :
    (d^2)⁻¹ ≤ cauchySeparatedAffineEnvelope δ x := by
  unfold cauchySeparatedAffineEnvelope
  have hc0 (u : ℝ) : 0 ≤ separatedCentral δ u :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) _
  have ht0 (u : ℝ) : 0 ≤ separatedTail δ u :=
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) _
  by_cases hh : |x| ≤ δ
  · have hm : x ∈ Icc (-δ) δ := abs_le.mp hh
    have H := inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hD 2)
    rw [separatedCentral, indicator_of_mem hm]
    linarith only [H, ht0 x, ht0 (-x)]
  · have hn := lt_of_not_ge hh
    have hab : 0 < |x| := hδ.trans hn
    have H := inv_anti₀ (sq_pos_of_pos hab) (pow_le_pow_left₀ hab.le hx 2)
    rw [sq_abs] at H
    rcases abs_cases x with ⟨he,hsgn⟩ | ⟨he,hsgn⟩
    · have hp : x ∈ Ioi δ := by rwa [he] at hn
      have hP : separatedTail δ x = (x^2)⁻¹ := by
        rw [separatedTail, indicator_of_mem hp]
      rw [hP]
      linarith only [H, hc0 x, ht0 (-x)]
    · have hp : -x ∈ Ioi δ := by rwa [he] at hn
      have hN : separatedTail δ (-x) = (x^2)⁻¹ := by
        rw [separatedTail, indicator_of_mem hp, neg_sq]
      rw [hN]
      linarith only [H, hc0 x, ht0 x]

/-- Affine line parametrization; any measurable parameter restriction
may be used (in particular the full line or either ray). -/
def cauchySeparatedLine (o d : ℂ) (t : ℝ) : ℂ := o + (t : ℂ) * d

private theorem separatedLine_project (o d z : ℂ) (hd : ‖d‖ = 1) (t : ℝ) :
    |t - cauchyArcUnitProjection d (z-o)| ≤ ‖cauchySeparatedLine o d t - z‖ := by
  let P := cauchyArcUnitProjection d
  have hunit : (starRingEnd ℂ) d * d = 1 := by rw [Complex.conj_mul', hd]; norm_num
  have hlin : P (cauchySeparatedLine o d t - z) = t - P (z-o) := by
    change ((starRingEnd ℂ) d * (o + (t : ℂ)*d - z)).re =
      t - ((starRingEnd ℂ) d * (z-o)).re
    rw [show (starRingEnd ℂ) d * (o + (t : ℂ)*d - z) =
      (t : ℂ) * ((starRingEnd ℂ) d * d) - (starRingEnd ℂ) d * (z-o) by ring,
      hunit, mul_one, Complex.sub_re, Complex.ofReal_re]
  calc
    _ = |P (cauchySeparatedLine o d t - z)| := by rw [hlin]
    _ ≤ _ := by
      change |((starRingEnd ℂ) d * (cauchySeparatedLine o d t-z)).re| ≤ _
      exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj, hd, one_mul])

private theorem separatedLine_continuous (o d : ℂ) : Continuous (cauchySeparatedLine o d) := by
  unfold cauchySeparatedLine
  fun_prop

private theorem separatedFiniteLine_product_sq
    {γ v : ℝ → ℂ} {L δ : ℝ} (A : CauchyFiniteArcData γ v L) (hδ : 0 < δ)
    {R : Set ℝ} (hR : MeasurableSet R) {o d σ : ℂ} (hd : ‖d‖ = 1) (hσ : ‖σ‖ = 1)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ R, δ ≤ ‖cauchySeparatedLine o d t - γ s‖) :
    let K := cauchySeparatedKernel (Icc 0 L) R γ (cauchySeparatedLine o d) (fun _ => d) σ
    Measurable K ∧
      Integrable (fun z => ‖K z‖^2) ((volume : Measure ℝ).prod volume) ∧
      (∫ z, ‖K z‖^2 ∂((volume : Measure ℝ).prod volume)) ≤
        ((2 * Real.pi)⁻¹)^2*(4*L/δ) := by
  intro K
  let c : ℝ := (2 * Real.pi)⁻¹
  have hm : Measurable K := cauchySeparatedKernel_measurable measurableSet_Icc hR
    A.continuousOn (separatedLine_continuous o d).continuousOn continuousOn_const
    (fun s hs t ht => norm_pos_iff.mp (hδ.trans_le (hsep s hs t ht))) σ
  have hout (s : ℝ) (hs : s ∉ Icc 0 L) (t : ℝ) : K (s,t) = 0 :=
    indicator_of_notMem (show (s,t) ∉ Icc 0 L ×ˢ R from fun hz => hs hz.1) _
  have hrow (s : ℝ) : Integrable (fun t => ‖K (s,t)‖^2) volume ∧
      (∫ t, ‖K (s,t)‖^2) ≤ c^2 * (4/δ) := by
    let p := cauchyArcUnitProjection d (γ s-o)
    obtain ⟨hI, he⟩ := separatedEnvelope_shift hδ p
    have H := hI.const_mul (c^2)
    have hpt (t : ℝ) : ‖K (s,t)‖^2 ≤ c^2 * cauchySeparatedAffineEnvelope δ (t-p) := by
      by_cases hz : (s,t) ∈ Icc 0 L ×ˢ R
      · change ‖cauchySeparatedKernel (Icc 0 L) R γ (cauchySeparatedLine o d)
          (fun _ => d) σ (s,t)‖^2 ≤ _
        rw [separatedKernel_norm hσ hz.1 hz.2 hd, mul_pow]
        change c^2 * ‖cauchySeparatedLine o d t - γ s‖⁻¹ ^ 2 ≤ _
        rw [inv_pow ‖cauchySeparatedLine o d t - γ s‖ 2]
        exact mul_le_mul_of_nonneg_left
          (separatedEnvelope_sq_le_inv_sq hδ (hsep s hz.1 t hz.2)
            (separatedLine_project o d (γ s) hd t)) (sq_nonneg _)
      · change ‖(Icc 0 L ×ˢ R).indicator _ (s,t)‖^2 ≤ _
        rw [indicator_of_notMem hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (sq_nonneg _) (cauchySeparatedAffineEnvelope_nonneg _ _)
    have hme : Measurable (fun t => ‖K (s,t)‖^2) :=
      (hm.comp (measurable_const.prodMk measurable_id)).norm.pow_const _
    have hi : Integrable (fun t => ‖K (s,t)‖^2) volume := by
      refine H.mono' hme.aestronglyMeasurable (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt t
    refine ⟨hi, (integral_mono hi H hpt).trans_eq ?_⟩
    rw [integral_const_mul, he]
  obtain ⟨hI,hB⟩ := separatedSquareKernel_finiteTarget hm A.length_nonneg hout hrow
  refine ⟨hm,hI,hB.trans_eq ?_⟩
  change c^2*(4/δ)*L = c^2*(4*L/δ)
  ring

/-- Finite arc versus a separated affine line or ray, in BOTH orders.
The only geometric gap assumption is on the chosen measurable ray subset,
so the perpendicular distance to the entire ambient line is not silently
assumed. The compact side is extended by zero to the full L² space. -/
theorem cauchySeparated_finite_line_both
    {γ v : ℝ → ℂ} {L δ : ℝ} (A : CauchyFiniteArcData γ v L) (hδ : 0 < δ)
    {R : Set ℝ} (hR : MeasurableSet R) {o d σ τ : ℂ} (hd : ‖d‖ = 1)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ R, δ ≤ ‖cauchySeparatedLine o d t - γ s‖) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ √(4*L/δ)/(2*Real.pi) ∧
      ‖U‖ ≤ √(4*L/δ)/(2*Real.pi) ∧
      (∀ f, (T f : ℝ → ℂ) =ᵐ[volume]
        cauchySeparatedPhysicalApply (Icc 0 L) R γ (cauchySeparatedLine o d) (fun _ => d) σ f) ∧
      (∀ f, (U f : ℝ → ℂ) =ᵐ[volume]
        cauchySeparatedPhysicalApply R (Icc 0 L) (cauchySeparatedLine o d) γ v τ f) := by
  let K := cauchySeparatedKernel (Icc 0 L) R γ (cauchySeparatedLine o d) (fun _ => d) σ
  let J := cauchySeparatedKernel R (Icc 0 L) (cauchySeparatedLine o d) γ v τ
  let C := ((2 * Real.pi)⁻¹)^2*(4*L/δ)
  have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) <|
    div_nonneg (mul_nonneg (by norm_num) A.length_nonneg) hδ.le
  have hB : Measurable K ∧ Integrable (fun z => ‖K z‖^2) ((volume : Measure ℝ).prod volume) ∧
      (∫ z, ‖K z‖^2 ∂((volume : Measure ℝ).prod volume)) ≤ C :=
    separatedFiniteLine_product_sq A hδ hR hd hσ hsep
  have hj : Measurable J := cauchySeparatedKernel_measurable hR measurableSet_Icc
    (separatedLine_continuous o d).continuousOn A.continuousOn A.tangent_continuous
    (fun s hs t ht => by
      apply norm_pos_iff.mp
      rw [norm_sub_rev]
      exact hδ.trans_le (hsep t ht s hs)) τ
  have hsym (z : ℝ × ℝ) : ‖J z‖^2 = ‖K z.swap‖^2 := by
    rcases z with ⟨s,t⟩
    by_cases hz : (s,t) ∈ R ×ˢ Icc 0 L
    · change ‖cauchySeparatedKernel R (Icc 0 L) (cauchySeparatedLine o d) γ v τ (s,t)‖^2 =
        ‖cauchySeparatedKernel (Icc 0 L) R γ (cauchySeparatedLine o d) (fun _ => d) σ (t,s)‖^2
      rw [separatedKernel_norm hτ hz.1 hz.2 (A.tangent_unit t hz.2),
        separatedKernel_norm hσ hz.2 hz.1 hd, norm_sub_rev]
    · have hzs : (t,s) ∉ Icc 0 L ×ˢ R := fun h => hz ⟨h.2,h.1⟩
      simp only [J, K, Prod.swap, cauchySeparatedKernel, indicator_of_notMem hz, indicator_of_notMem hzs]
  have hJI : Integrable (fun z => ‖J z‖^2) ((volume : Measure ℝ).prod volume) :=
    hB.2.1.swap.congr (ae_of_all _ fun z => (hsym z).symm)
  have hJB : (∫ z, ‖J z‖^2 ∂((volume : Measure ℝ).prod volume)) ≤ C := by
    simp_rw [hsym]
    rw [integral_prod_swap (fun z => ‖K z‖^2)]
    exact hB.2.2
  obtain ⟨T, hT, hrepT⟩ := separatedKernel_operator hR hB.1 hB.2.1 hc hB.2.2
  obtain ⟨U, hU, hrepU⟩ := separatedKernel_operator measurableSet_Icc hj hJI hc hJB
  have hC : √C = √(4*L/δ)/(2 * Real.pi) := by
    have hnon : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    change √(((2*Real.pi)⁻¹)^2*(4*L/δ)) = _
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnon,
      div_eq_mul_inv (√(4*L/δ)) (2*Real.pi), mul_comm]
  exact ⟨T,U,hT.trans_eq hC,hU.trans_eq hC,fun f => (hrepT f).2,fun f => (hrepU f).2⟩

end Nuttall.DeficitI
