import Nuttall.DeficitICauchyTouchingArcOperator
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# L² parameter transport for piecewise Cauchy operators

Restriction and zero extension reconcile operators constructed on a positive
arclength domain with the full-line parameter spaces of the contour matrix.
The constructions preserve the actual a.e. integral formulas, not merely
operator bounds. They make no assertion about the geometry of the contour.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Nuttall.DeficitI

section Restrict

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Evaluate the same representative using the restricted measure. -/
def cauchyLpRestrict (μ : Measure α) (S : Set α) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.restrict S) := by
  let F (f : Lp ℂ 2 μ) : Lp ℂ 2 (μ.restrict S) :=
    ((Lp.memLp f).restrict S).toLp f
  have ha (f : Lp ℂ 2 μ) : (F f : α → ℂ) =ᵐ[μ.restrict S] f :=
    ((Lp.memLp f).restrict S).coeFn_toLp
  let A : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (μ.restrict S) :=
    { toFun := F
      map_add' := by
        intro f g
        apply Lp.ext
        have hfg := (Lp.coeFn_add f g).filter_mono (ae_mono (Measure.restrict_le_self (s := S)))
        filter_upwards [ha (f+g), ha f, ha g, hfg, Lp.coeFn_add (F f) (F g)]
          with x h1 h2 h3 h4 h5
        change F (f+g) x = (F f+F g) x
        rw [h1,h4,h5,Pi.add_apply,Pi.add_apply,h2,h3]
      map_smul' := by
        intro c f
        apply Lp.ext
        have hcf := (Lp.coeFn_smul c f).filter_mono (ae_mono (Measure.restrict_le_self (s := S)))
        filter_upwards [ha (c • f), ha f, hcf, Lp.coeFn_smul c (F f)] with x h1 h2 h3 h4
        change F (c • f) x = (c • F f) x
        rw [h1,h3,h4,Pi.smul_apply,Pi.smul_apply,h2] }
  refine A.mkContinuous 1 fun f => ?_
  change ‖F f‖ ≤ 1*‖f‖
  rw [Lp.norm_toLp, one_mul, Lp.norm_def f]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_restrict_le f _ _ _)

theorem cauchyLpRestrict_ae (S : Set α) (f : Lp ℂ 2 μ) :
    (cauchyLpRestrict μ S f : α → ℂ) =ᵐ[μ.restrict S] f :=
  ((Lp.memLp f).restrict S).coeFn_toLp

theorem cauchyLpRestrict_norm_apply_le (S : Set α) (f : Lp ℂ 2 μ) :
    ‖cauchyLpRestrict μ S f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def (cauchyLpRestrict μ S f), Lp.norm_def f,
    eLpNorm_congr_ae (cauchyLpRestrict_ae S f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_restrict_le f _ _ _)

theorem cauchyLpRestrict_norm_le (μ : Measure α) (S : Set α) : ‖cauchyLpRestrict μ S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa only [one_mul] using cauchyLpRestrict_norm_apply_le S f

/-- The extension is a complex-linear isometry because its full-space
Lp norm is exactly the restricted-measure Lp norm. -/
def cauchyLpZeroExtend (μ : Measure α) {S : Set α} (hS : MeasurableSet S) :
    Lp ℂ 2 (μ.restrict S) →ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let F (f : Lp ℂ 2 (μ.restrict S)) : Lp ℂ 2 μ :=
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp f)).toLp (S.indicator f)
  have ha (f : Lp ℂ 2 (μ.restrict S)) : (F f : α → ℂ) =ᵐ[μ] S.indicator f :=
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp f)).coeFn_toLp
  refine ⟨{ toFun := F, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro f g
    apply Lp.ext
    have H := (ae_eq_restrict_iff_indicator_ae_eq hS).1 (Lp.coeFn_add f g)
    filter_upwards [ha (f+g), ha f, ha g, H, Lp.coeFn_add (F f) (F g)] with x h1 h2 h3 h4 h5
    change F (f+g) x = (F f+F g) x
    rw [h1,h4,h5,Pi.add_apply,h2,h3]
    exact congrFun (indicator_add S (f : α → ℂ) (g : α → ℂ)) x
  · intro c f
    apply Lp.ext
    have H := (ae_eq_restrict_iff_indicator_ae_eq hS).1 (Lp.coeFn_smul c f)
    filter_upwards [ha (c • f), ha f, H, Lp.coeFn_smul c (F f)] with x h1 h2 h3 h4
    change F (c • f) x = (c • F f) x
    rw [h1,h3,h4,Pi.smul_apply,h2]
    exact congrFun (indicator_smul S (fun _ => c) (f : α → ℂ)) x
  · intro f
    change ‖F f‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, Lp.norm_def f]

theorem cauchyLpZeroExtend_ae {S : Set α} (hS : MeasurableSet S) (f : Lp ℂ 2 (μ.restrict S)) :
    (cauchyLpZeroExtend μ hS f : α → ℂ) =ᵐ[μ] S.indicator f :=
  ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (Lp.memLp f)).coeFn_toLp

theorem cauchyLpRestrict_zeroExtend {S : Set α} (hS : MeasurableSet S) (f : Lp ℂ 2 (μ.restrict S)) :
    cauchyLpRestrict μ S (cauchyLpZeroExtend μ hS f) = f := by
  apply Lp.ext
  exact (cauchyLpRestrict_ae S (cauchyLpZeroExtend μ hS f)).trans
    (((cauchyLpZeroExtend_ae hS f).filter_mono (ae_mono Measure.restrict_le_self)).trans
      (indicator_ae_eq_restrict hS.nullMeasurableSet))

/-- The full-space projection onto data supported in S. -/
def cauchyLpSupportProjection (μ : Measure α) {S : Set α} (hS : MeasurableSet S) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (cauchyLpZeroExtend μ hS).toContinuousLinearMap.comp (cauchyLpRestrict μ S)

theorem cauchyLpSupportProjection_ae {S : Set α} (hS : MeasurableSet S) (f : Lp ℂ 2 μ) :
    (cauchyLpSupportProjection μ hS f : α → ℂ) =ᵐ[μ] S.indicator f :=
  (cauchyLpZeroExtend_ae hS (cauchyLpRestrict μ S f)).trans
    ((ae_eq_restrict_iff_indicator_ae_eq hS).1 (cauchyLpRestrict_ae S f))

theorem cauchyLpSupportProjection_norm_le {S : Set α} (hS : MeasurableSet S) :
    ‖cauchyLpSupportProjection μ hS‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖cauchyLpZeroExtend μ hS (cauchyLpRestrict μ S f)‖ ≤ 1 * ‖f‖
  rw [LinearIsometry.norm_map, one_mul]
  exact cauchyLpRestrict_norm_apply_le S f

theorem cauchyLpSupportProjection_idempotent {S : Set α} (hS : MeasurableSet S) :
    (cauchyLpSupportProjection μ hS).comp (cauchyLpSupportProjection μ hS) =
      cauchyLpSupportProjection μ hS := by
  apply ContinuousLinearMap.ext
  intro f
  change cauchyLpZeroExtend μ hS
      (cauchyLpRestrict μ S (cauchyLpZeroExtend μ hS (cauchyLpRestrict μ S f))) =
    cauchyLpZeroExtend μ hS (cauchyLpRestrict μ S f)
  rw [cauchyLpRestrict_zeroExtend]

end Restrict

theorem cauchyLpSupportProjection_Icc_eq_arc (L : ℝ) :
    cauchyLpSupportProjection (volume : Measure ℝ) (measurableSet_Icc (a := 0) (b := L)) =
      cauchyArcL2Projection L := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (cauchyLpSupportProjection_ae measurableSet_Icc f).trans (cauchyArcL2Projection_ae L f).symm

/-- Lift a positive-coordinate block to the common padded full-line space. -/
def cauchyPositiveBlockToFullLine (T : CauchyPositiveL2 →L[ℂ] CauchyPositiveL2) : CauchyArcOp :=
  (cauchyLpZeroExtend volume (measurableSet_Ioi (a := (0 : ℝ)))).toContinuousLinearMap.comp
    (T.comp (cauchyLpRestrict volume (Ioi 0)))

/-- The block norm is preserved exactly, not only bounded above. -/
theorem cauchyPositiveBlockToFullLine_norm (T : CauchyPositiveL2 →L[ℂ] CauchyPositiveL2) :
    ‖cauchyPositiveBlockToFullLine T‖ = ‖T‖ := by
  change (Lp ℂ 2 ((volume : Measure ℝ).restrict (Ioi 0))) →L[ℂ]
    (Lp ℂ 2 ((volume : Measure ℝ).restrict (Ioi 0))) at T
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    change ‖cauchyLpZeroExtend volume measurableSet_Ioi
        (T (cauchyLpRestrict volume (Ioi (0 : ℝ)) f))‖ ≤ ‖T‖ * ‖f‖
    rw [LinearIsometry.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (cauchyLpRestrict_norm_apply_le _ _) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    let F := cauchyLpZeroExtend volume (measurableSet_Ioi (a := (0 : ℝ))) f
    have H := ContinuousLinearMap.le_opNorm (cauchyPositiveBlockToFullLine T) F
    change ‖cauchyLpZeroExtend volume measurableSet_Ioi
        (T (cauchyLpRestrict volume (Ioi (0 : ℝ)) F))‖ ≤ ‖cauchyPositiveBlockToFullLine T‖ * ‖F‖ at H
    simpa only [F, cauchyLpRestrict_zeroExtend, LinearIsometry.norm_map] using H

/-- This padding preserves strong convergence as well as operator bounds. -/
theorem cauchyPositiveBlockToFullLine_strongLimit
    {β : Type*} {l : Filter β}
    (T : β → (CauchyPositiveL2 →L[ℂ] CauchyPositiveL2))
    (U : CauchyPositiveL2 →L[ℂ] CauchyPositiveL2)
    (hl : ∀ f : CauchyPositiveL2, Tendsto (fun b => T b f) l (𝓝 (U f)))
    (f : CauchyArcL2) :
    Tendsto (fun b => cauchyPositiveBlockToFullLine (T b) f) l
      (𝓝 (cauchyPositiveBlockToFullLine U f)) := by
  let E := (cauchyLpZeroExtend volume (measurableSet_Ioi (a := (0 : ℝ)))).toContinuousLinearMap
  exact (E.continuous.tendsto _).comp (hl (cauchyLpRestrict volume (Ioi (0 : ℝ)) f))

/-- A positive-space integral representation becomes the same normalized
row on the padded space, with source restricted and target zero-extended. -/
theorem cauchyPositiveBlockToFullLine_ae_integral
    {T : CauchyPositiveL2 →L[ℂ] CauchyPositiveL2} {K : ℝ × ℝ → ℂ}
    (hT : ∀ f : CauchyPositiveL2, (T f : ℝ → ℂ) =ᵐ[cauchyRayMeasure]
      fun s => ∫ t, K (s,t) * f t ∂cauchyRayMeasure)
    (f : CauchyArcL2) :
    (cauchyPositiveBlockToFullLine T f : ℝ → ℂ) =ᵐ[volume]
      (Ioi 0).indicator (fun s => ∫ t in Ioi 0, K (s,t) * f t) := by
  let R := cauchyLpRestrict volume (Ioi (0 : ℝ))
  have hr : (R f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] f := cauchyLpRestrict_ae _ _
  have he (s : ℝ) : (∫ t, K (s,t) * R f t ∂cauchyRayMeasure) =
      ∫ t in Ioi 0, K (s,t) * f t := by
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    rw [ht]
  exact (cauchyLpZeroExtend_ae measurableSet_Ioi (T (R f))).trans
    ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).1
      ((hT (R f)).trans (ae_of_all _ he)))

/-- For finite touching arcs the actual source and target restrictions
are already contained in the physical block. Neither doubles its support
nor changes the Cauchy normalization when it is padded. -/
theorem cauchyPositiveBlockToFullLine_touching_physical
    {T : CauchyPositiveL2 →L[ℂ] CauchyPositiveL2}
    {γ η w : ℝ → ℂ} {σ : ℂ} {L M : ℝ}
    (hT : ∀ f : CauchyPositiveL2, (T f : ℝ → ℂ) =ᵐ[cauchyRayMeasure]
      touchingArcPhysicalApply γ η w σ L M f)
    (f : CauchyArcL2) :
    (cauchyPositiveBlockToFullLine T f : ℝ → ℂ) =ᵐ[volume]
      (Ioc 0 L).indicator (fun s => ∫ t in Ioc 0 M,
        (cauchyArcCauchyScale σ * (w t / (η t - γ s))) * f t) := by
  let R := cauchyLpRestrict volume (Ioi (0 : ℝ))
  have hr : (R f : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 M)] f :=
    (cauchyLpRestrict_ae _ f).filter_mono (ae_mono
      (Measure.restrict_mono_set _ (fun _ ht => ht.1)))
  refine (cauchyLpZeroExtend_ae measurableSet_Ioi (T (R f))).trans
    (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).1 (hT (R f))).trans
      (ae_of_all _ fun s => ?_))
  unfold touchingArcPhysicalApply
  by_cases hs : s ∈ Ioc 0 L
  · have hs' : s ∈ Ioi (0 : ℝ) := hs.1
    rw [indicator_of_mem hs', indicator_of_mem hs, indicator_of_mem hs]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    exact congrArg (fun u : ℂ => (cauchyArcCauchyScale σ * (w t / (η t - γ s))) * u) ht
  · rw [indicator_of_notMem hs]
    by_cases hs' : s ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hs', indicator_of_notMem hs]
    · rw [indicator_of_notMem hs']


/-- Reversal of arclength preserves real Lebesgue measure. -/
theorem cauchyArcReverse_measurePreserving (L : ℝ) :
    MeasurePreserving (fun s : ℝ => L-s) volume volume :=
  Measure.measurePreserving_sub_left volume L

theorem cauchyArcReverse_preimage_Icc (L : ℝ) :
    (fun s : ℝ => L-s) ⁻¹' (Icc 0 L) = Icc 0 L := by
  ext s
  change (0 ≤ L-s ∧ L-s ≤ L) ↔ (0 ≤ s ∧ s ≤ L)
  constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2], by linarith [h.1,h.2]⟩

theorem cauchyArcReverse_interval_measurePreserving (L : ℝ) :
    MeasurePreserving (fun s : ℝ => L-s) ((volume : Measure ℝ).restrict (Icc 0 L))
      ((volume : Measure ℝ).restrict (Icc 0 L)) := by
  have H := (cauchyArcReverse_measurePreserving L).restrict_preimage (measurableSet_Icc (a := 0) (b := L))
  rwa [cauchyArcReverse_preimage_Icc] at H

/-- Pullback by reversal on the full parameter line. -/
def cauchyArcReverse (L : ℝ) : CauchyArcL2 →ₗᵢ[ℂ] CauchyArcL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun s => L-s) (cauchyArcReverse_measurePreserving L)

/-- The same reversal as an isometry of just the finite arc's L² space. -/
def cauchyArcReverseOnInterval (L : ℝ) :
    Lp ℂ 2 ((volume : Measure ℝ).restrict (Icc 0 L)) →ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).restrict (Icc 0 L)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun s => L-s) (cauchyArcReverse_interval_measurePreserving L)

theorem cauchyArcReverse_ae (L : ℝ) (f : CauchyArcL2) :
    (cauchyArcReverse L f : ℝ → ℂ) =ᵐ[volume] fun s => f (L-s) :=
  Lp.coeFn_compMeasurePreserving f (cauchyArcReverse_measurePreserving L)

theorem cauchyArcReverseOnInterval_ae (L : ℝ)
    (f : Lp ℂ 2 ((volume : Measure ℝ).restrict (Icc 0 L))) :
    (cauchyArcReverseOnInterval L f : ℝ → ℂ) =ᵐ[volume.restrict (Icc 0 L)] fun s => f (L-s) :=
  Lp.coeFn_compMeasurePreserving f (cauchyArcReverse_interval_measurePreserving L)

theorem cauchyArcReverse_involutive (L : ℝ) (f : CauchyArcL2) :
    cauchyArcReverse L (cauchyArcReverse L f) = f := by
  apply Lp.ext
  have H := (cauchyArcReverse_measurePreserving L).quasiMeasurePreserving.ae_eq_comp
    (cauchyArcReverse_ae L f)
  filter_upwards [cauchyArcReverse_ae L (cauchyArcReverse L f), H] with s h1 h2
  change cauchyArcReverse L f (L-s) = f (L-(L-s)) at h2
  rw [h1,h2]
  congr 1
  ring

/-- Pullback at the other endpoint is compatible with restriction to the
physical finite arclength interval. -/
theorem cauchyArcReverse_restrict (L : ℝ) (f : CauchyArcL2) :
    cauchyLpRestrict volume (Icc 0 L) (cauchyArcReverse L f) =
      cauchyArcReverseOnInterval L (cauchyLpRestrict volume (Icc 0 L) f) := by
  apply Lp.ext
  have H := (cauchyArcReverse_interval_measurePreserving L).quasiMeasurePreserving.ae_eq_comp
    (cauchyLpRestrict_ae (Icc 0 L) f)
  filter_upwards [cauchyLpRestrict_ae (Icc 0 L) (cauchyArcReverse L f),
    (cauchyArcReverse_ae L f).filter_mono (ae_mono Measure.restrict_le_self),
    cauchyArcReverseOnInterval_ae L (cauchyLpRestrict volume (Icc 0 L) f), H]
    with s h1 h2 h3 h4
  rw [h1,h2,h3]
  exact h4.symm

/-- Reverse independently the target and source parameter coordinates.
This changes arclength variables, not the physical Cauchy orientation. -/
def cauchyArcReverseBlock (Lt Ls : ℝ) (T : CauchyArcOp) : CauchyArcOp :=
  (cauchyArcReverse Lt).toContinuousLinearMap.comp (T.comp (cauchyArcReverse Ls).toContinuousLinearMap)

theorem cauchyArcReverseBlock_norm (Lt Ls : ℝ) (T : CauchyArcOp) :
    ‖cauchyArcReverseBlock Lt Ls T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    change ‖cauchyArcReverse Lt (T (cauchyArcReverse Ls f))‖ ≤ ‖T‖ * ‖f‖
    rw [LinearIsometry.norm_map, ← (cauchyArcReverse Ls).norm_map f]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    have H := ContinuousLinearMap.le_opNorm (cauchyArcReverseBlock Lt Ls T) (cauchyArcReverse Ls f)
    change ‖cauchyArcReverse Lt (T (cauchyArcReverse Ls (cauchyArcReverse Ls f)))‖ ≤
      ‖cauchyArcReverseBlock Lt Ls T‖ * ‖cauchyArcReverse Ls f‖ at H
    simpa only [LinearIsometry.norm_map, cauchyArcReverse_involutive] using H

/-- Change variables in both coordinates, without inserting any new
normalization. In a physical kernel with oriented source tangent w, its
numerator becomes w(Ls−t); if instead using the tangent of the reversed
parametrization, this corresponds to flipping its orientation factor. -/
theorem cauchyArcReverseBlock_ae_integral (Lt Ls : ℝ) {T : CauchyArcOp} {K : ℝ × ℝ → ℂ}
    (hT : ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[volume]
      fun s => ∫ t, K (s,t) * f t) (f : CauchyArcL2) :
    (cauchyArcReverseBlock Lt Ls T f : ℝ → ℂ) =ᵐ[volume]
      fun s => ∫ t, K (Lt-s,Ls-t) * f t := by
  let f' := cauchyArcReverse Ls f
  have H := (cauchyArcReverse_measurePreserving Lt).quasiMeasurePreserving.ae_eq_comp (hT f')
  filter_upwards [cauchyArcReverse_ae Lt (T f'), H] with s hs hTs
  change cauchyArcReverse Lt (T f') s = ∫ t, K (Lt-s,Ls-t) * f t
  change T f' (Lt-s) = ∫ t, K (Lt-s,t) * f' t at hTs
  rw [hs,hTs]
  have hI : (∫ t, K (Lt-s,t)*f' t) = ∫ t, K (Lt-s,t)*f (Ls-t) := by
    apply integral_congr_ae
    filter_upwards [cauchyArcReverse_ae Ls f] with t ht
    exact congrArg (fun u : ℂ => K (Lt-s,t)*u) ht
  rw [hI]
  have hsub := (cauchyArcReverse_measurePreserving Ls).integral_comp
    (measurableEmbedding_subLeft Ls) (fun t => K (Lt-s,t)*f (Ls-t))
  simpa only [sub_sub_cancel] using hsub.symm

end Nuttall.DeficitI
