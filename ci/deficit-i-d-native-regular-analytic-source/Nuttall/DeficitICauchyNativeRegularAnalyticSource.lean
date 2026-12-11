import Nuttall.DeficitICauchyLensEndpointOffContour

/-! Reuse D's native finite-source constructor on a genuine regular
continuation (turn, parallel arm or original-height middle graph).
The arclength support, orientation and exact physical carrier remain
those of the original regular curve. -/

noncomputable section

open Complex Set

namespace Nuttall.DeficitI.CauchyRegularCurveData

variable {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}

/-- Use the existing finite source constructor, including its exact
measurable zero padding and actual tangent. -/
def nativeAnalyticSource (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    CauchyAnalyticSource :=
  endpointFiniteSource D.arclengthParam.toFiniteArcData

theorem nativeAnalyticSource_support (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    D.nativeAnalyticSource.support = Icc 0 (cauchyCurveArclength v a b) := rfl

theorem nativeAnalyticSource_point (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    EqOn D.nativeAnalyticSource.point (cauchyCurveArclengthParam γ v a lo hi)
      (Icc 0 (cauchyCurveArclength v a b)) := by
  intro s hs
  exact indicator_of_mem hs (cauchyCurveArclengthParam γ v a lo hi)

theorem nativeAnalyticSource_tangent (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    EqOn D.nativeAnalyticSource.tangent (cauchyCurveArclengthTangent v a lo hi)
      (Icc 0 (cauchyCurveArclength v a b)) := by
  intro s hs
  exact indicator_of_mem hs (cauchyCurveArclengthTangent v a lo hi)

/-- The closure of the native support is exactly the original closed
arc, not an added piece due to padding. -/
theorem nativeAnalyticSource_closedSource (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    D.nativeAnalyticSource.closedSource = γ '' Icc a b := by
  unfold CauchyAnalyticSource.closedSource
  rw [D.nativeAnalyticSource_support,Set.image_congr D.nativeAnalyticSource_point,
    D.arclengthParam_image]
  have hC : ContinuousOn γ (Icc a b) := fun s hs =>
    (D.curve_deriv s (D.compact_subset hs)).continuousAt.continuousWithinAt
  exact (isCompact_Icc.image_of_continuousOn hC).isClosed.closure_eq

/-- True point injectivity survives the arclength inverse. This is
needed only on the support; the padded continuation is not claimed
to be globally injective. -/
theorem nativeAnalyticSource_injOn
    (D : CauchyRegularCurveData γ v w lo a b hi m M V) (hγ : InjOn γ (Icc a b)) :
    InjOn D.nativeAnalyticSource.point D.nativeAnalyticSource.support := by
  rw [D.nativeAnalyticSource_support]
  intro s hs t ht h
  have e := (D.nativeAnalyticSource_point hs).symm.trans (h.trans (D.nativeAnalyticSource_point ht))
  exact D.inverse_strictMonoOn.injOn hs ht (hγ (D.inverse_mem hs) (D.inverse_mem ht) e)

/-- In particular both actually guarded splices and the true central
translate retain injectivity in their original physical heights. -/
theorem nativeAnalyticSource_injOn_height_graph {g : ℝ → ℝ}
    (D : CauchyRegularCurveData (fun y => ((g y : ℝ) : ℂ)+(y : ℂ)*Complex.I)
      v w lo a b hi m M V) :
    InjOn D.nativeAnalyticSource.point D.nativeAnalyticSource.support := by
  apply D.nativeAnalyticSource_injOn
  intro x _ y _ h
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add] using congrArg Complex.im h

end Nuttall.DeficitI.CauchyRegularCurveData
