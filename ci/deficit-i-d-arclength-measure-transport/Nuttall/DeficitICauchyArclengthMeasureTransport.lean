import Nuttall.DeficitICauchyArclengthParam
import Nuttall.DeficitICauchyHeightCompactTaylor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Exact paired transport between a regular curve's original parameter
with arclength density and its unit-speed parameter with Lebesgue
measure. Clamps give globally measurable representatives without
changing any values on the two closed physical supports. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
open ContinuousLinearMap

namespace Nuttall.DeficitI

def d8CurveClampedSpeedMeasure (v : ℝ → ℂ) (a b : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Icc a b)).withDensity fun x =>
    ENNReal.ofReal ‖v (d8HeightClamp a b x)‖

/-- Push forward the actual speed-weighted parameter by the native
arclength primitive. The one-dimensional determinant is the true
norm of the curve velocity, including at the interval endpoints. -/
theorem CauchyRegularCurveData.arclength_map_speedMeasure
    {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    Measure.map (cauchyCurveArclength v a) (d8CurveClampedSpeedMeasure v a b) =
      (volume : Measure ℝ).restrict (Icc 0 (cauchyCurveArclength v a b)) := by
  have hA (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (cauchyCurveArclength v a) ‖v x‖ (Icc a b) x :=
    (cauchyCurveArclength_hasStrictDerivAt D.left_mem (D.compact_subset hx)
      D.velocity_continuousOn).hasDerivAt.hasDerivWithinAt
  have hinj : InjOn (cauchyCurveArclength v a) (Icc a b) :=
    ((cauchyCurveArclength_strictMonoOn D.left_mem D.velocity_continuousOn D.regular).mono
      D.compact_subset).injOn
  have H := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure ℝ)
    measurableSet_Icc.nullMeasurableSet (fun x hx => (hA x hx).hasFDerivWithinAt) hinj
  have hν : d8CurveClampedSpeedMeasure v a b =
      ((volume : Measure ℝ).restrict (Icc a b)).withDensity fun x => ENNReal.ofReal ‖v x‖ := by
    unfold d8CurveClampedSpeedMeasure
    apply withDensity_congr_ae
    have hS : MeasurableSet (Icc a b) := measurableSet_Icc
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hS] with x hx
    change ENNReal.ofReal ‖v (d8HeightClamp a b x)‖ = ENNReal.ofReal ‖v x‖
    rw [d8HeightClamp_eq hx]
  rw [hν]
  simpa only [det_toSpanSingleton,abs_of_nonneg (norm_nonneg _),D.arclength_image] using H

/-- Two exact measure-preserving representatives, inverse on the
whole closed supports. The original curve and unit tangent are
recovered pointwise from the same arclength parameter. -/
theorem CauchyRegularCurveData.arclength_measurePreserving_pair
    {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    let L := cauchyCurveArclength v a b
    let f := fun x => cauchyCurveArclength v a (d8HeightClamp a b x)
    let j := fun s => cauchyCurveArclengthInv v a lo hi (d8HeightClamp 0 L s)
    let ν := d8CurveClampedSpeedMeasure v a b
    let μ := (volume : Measure ℝ).restrict (Icc 0 L)
    MeasurePreserving f ν μ ∧ MeasurePreserving j μ ν ∧
      (∀ x ∈ Icc a b, f x ∈ Icc 0 L ∧ j (f x) = x) ∧
      (∀ s ∈ Icc 0 L, j s ∈ Icc a b ∧ f (j s) = s) ∧
      (f a = 0 ∧ f b = L ∧ j 0 = a ∧ j L = b) ∧
      (∀ x ∈ Icc a b,
        cauchyCurveArclengthParam γ v a lo hi (f x) = γ x ∧
        cauchyCurveArclengthTangent v a lo hi (f x) = cauchyCurveUnitTangent (v x)) := by
  intro L f j ν μ
  have hL : 0 ≤ L :=
    (mul_nonneg D.speed_pos.le (sub_nonneg.mpr D.ordered)).trans D.length_bounds.1
  have ha : a ∈ Icc a b := ⟨le_rfl,D.ordered⟩
  have hb : b ∈ Icc a b := ⟨D.ordered,le_rfl⟩
  have h0 : 0 ∈ Icc 0 L := ⟨le_rfl,hL⟩
  have hLL : L ∈ Icc 0 L := ⟨hL,le_rfl⟩
  have hf (x : ℝ) (hx : x ∈ Icc a b) : f x = cauchyCurveArclength v a x := by
    change cauchyCurveArclength v a (d8HeightClamp a b x) = _
    rw [d8HeightClamp_eq hx]
  have hj (s : ℝ) (hs : s ∈ Icc 0 L) : j s = cauchyCurveArclengthInv v a lo hi s := by
    change cauchyCurveArclengthInv v a lo hi (d8HeightClamp 0 L s) = _
    rw [d8HeightClamp_eq hs]
  have hfc : Continuous f := d8HeightClamp_comp_continuous D.ordered <| fun x hx =>
    (cauchyCurveArclength_hasStrictDerivAt D.left_mem (D.compact_subset hx)
      D.velocity_continuousOn).hasDerivAt.continuousAt.continuousWithinAt
  have hjc : Continuous j := d8HeightClamp_comp_continuous hL <| fun s hs =>
    (D.inverse_hasStrictDerivAt hs).hasDerivAt.continuousAt.continuousWithinAt
  have hfS (x : ℝ) (hx : x ∈ Icc a b) : f x ∈ Icc 0 L := by
    rw [hf x hx]
    change cauchyCurveArclength v a x ∈ Icc 0 (cauchyCurveArclength v a b)
    rw [← D.arclength_image]
    exact ⟨x,hx,rfl⟩
  have hjS (s : ℝ) (hs : s ∈ Icc 0 L) : j s ∈ Icc a b := by
    rw [hj s hs]
    exact D.inverse_mem hs
  have hLeft (x : ℝ) (hx : x ∈ Icc a b) : j (f x) = x := by
    rw [hj (f x) (hfS x hx),hf x hx]
    exact cauchyCurveArclengthInv_leftInvOn D.left_mem D.velocity_continuousOn
      D.regular (D.compact_subset hx)
  have hRight (s : ℝ) (hs : s ∈ Icc 0 L) : f (j s) = s := by
    rw [hf (j s) (hjS s hs),hj s hs]
    exact D.arclength_inverse hs
  have hνmem : ∀ᵐ x ∂ν, x ∈ Icc a b := by
    have hh : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc a b), x ∈ Icc a b :=
      ae_restrict_mem measurableSet_Icc
    exact hh.filter_mono (withDensity_absolutelyContinuous
      ((volume : Measure ℝ).restrict (Icc a b))
      (fun x => ENNReal.ofReal ‖v (d8HeightClamp a b x)‖)).ae_le
  have hMapF : Measure.map f ν = μ :=
    (Measure.map_congr (hνmem.mono fun x hx => hf x hx)).trans D.arclength_map_speedMeasure
  have hMapJ : Measure.map j μ = ν := calc
    _ = Measure.map j (Measure.map f ν) := by rw [hMapF]
    _ = Measure.map (j ∘ f) ν := Measure.map_map hjc.measurable hfc.measurable
    _ = Measure.map id ν := Measure.map_congr (hνmem.mono fun x hx => hLeft x hx)
    _ = _ := Measure.map_id
  refine ⟨⟨hfc.measurable,hMapF⟩,⟨hjc.measurable,hMapJ⟩,
    fun x hx => ⟨hfS x hx,hLeft x hx⟩,fun s hs => ⟨hjS s hs,hRight s hs⟩,
    ⟨(hf a ha).trans (cauchyCurveArclength_at_left v a),hf b hb,
      (hj 0 h0).trans D.inverse_left,(hj L hLL).trans D.inverse_right⟩,?_⟩
  intro x hx
  have hi : cauchyCurveArclengthInv v a lo hi (f x) = x :=
    (hj (f x) (hfS x hx)).symm.trans (hLeft x hx)
  rw [cauchyCurveArclengthParam,cauchyCurveArclengthTangent,hi]
  exact ⟨rfl,rfl⟩

end Nuttall.DeficitI
