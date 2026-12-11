import Nuttall.DeficitICauchyLensEndpointBlock

/-! Exact padding of a row between two restricted Lebesgue spaces.
Independent source restriction and target zero extension retain the
original physical row in the common full-line D8 interface. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Nuttall.DeficitI

/-- Pad the target and restrict the source; neither step modifies the
native source or target parameter inside its physical support. -/
def cauchyRestrictedBlockToFullLine {S R : Set ℝ} (hS : MeasurableSet S)
    (T : Lp ℂ 2 ((volume : Measure ℝ).restrict R) →L[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).restrict S)) : CauchyArcOp :=
  (cauchyLpZeroExtend (volume : Measure ℝ) hS).toContinuousLinearMap.comp
    (T.comp (cauchyLpRestrict (volume : Measure ℝ) R))

theorem cauchyRestrictedBlockToFullLine_norm_le {S R : Set ℝ} (hS : MeasurableSet S)
    (T : Lp ℂ 2 ((volume : Measure ℝ).restrict R) →L[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).restrict S)) :
    ‖cauchyRestrictedBlockToFullLine hS T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  change ‖cauchyLpZeroExtend (volume : Measure ℝ) hS
    (T (cauchyLpRestrict (volume : Measure ℝ) R f))‖ ≤ ‖T‖*‖f‖
  rw [LinearIsometry.norm_map]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (cauchyLpRestrict_norm_apply_le R f) (norm_nonneg _))

theorem cauchyRestrictedBlockToFullLine_physical
    {S R : Set ℝ} (hS : MeasurableSet S) {γ η w : ℝ → ℂ} {σ : ℂ}
    {T : Lp ℂ 2 ((volume : Measure ℝ).restrict R) →L[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).restrict S)}
    (hRow : ∀ f : Lp ℂ 2 ((volume : Measure ℝ).restrict R),
      (T f : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict S]
        fun s => ∫ t in R, (cauchyArcCauchyScale σ*(w t/(η t-γ s)))*f t) :
    CauchyEndpointBlockRep S R γ η w σ (cauchyRestrictedBlockToFullLine hS T) := by
  intro f
  let p := cauchyLpRestrict (volume : Measure ℝ) R f
  have hp : (p : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict R] f :=
    cauchyLpRestrict_ae R f
  have hInt (s : ℝ) : (∫ t in R, (cauchyArcCauchyScale σ*(w t/(η t-γ s)))*p t) =
      ∫ t in R, (cauchyArcCauchyScale σ*(w t/(η t-γ s)))*f t := by
    apply integral_congr_ae
    filter_upwards [hp] with t ht
    exact congrArg (fun z : ℂ => (cauchyArcCauchyScale σ*(w t/(η t-γ s)))*z) ht
  exact (cauchyLpZeroExtend_ae hS (T p)).trans
    ((ae_eq_restrict_iff_indicator_ae_eq hS).1 ((hRow p).trans (ae_of_all _ hInt)))

end Nuttall.DeficitI
