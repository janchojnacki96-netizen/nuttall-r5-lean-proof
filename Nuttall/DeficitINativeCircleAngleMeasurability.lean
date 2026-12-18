import Nuttall.DeficitINativeCircleRegularAnglePullback
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! The exact native affine angle pulls back arbitrary arclength-null
sets, not just the finite geometric bad angles. This transfers
measurability of the fixed literal D7 jump without reconstructing it. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory

set_option autoImplicit false

/-- Positive arclength scaling followed by an angular origin is
nonsingular for Lebesgue measure. -/
theorem quasiMeasurePreserving_native_affine_angle
    (θ₀ ρ : ℝ) (hρ : 0 < ρ) :
    QuasiMeasurePreserving (fun s : ℝ => θ₀+s/ρ) volume volume := by
  have hMul : QuasiMeasurePreserving (fun s : ℝ => s*ρ⁻¹) volume volume := by
    refine ⟨measurable_mul_const _,?_⟩
    rw [Real.map_volume_mul_right (inv_ne_zero hρ.ne')]
    exact Measure.smul_absolutelyContinuous
  have hAdd : QuasiMeasurePreserving (fun s : ℝ => θ₀+s) volume volume := by
    refine ⟨measurable_const_add _,?_⟩
    simpa only [(measurePreserving_add_left (volume : Measure ℝ) θ₀).map_eq] using
      (Measure.AbsolutelyContinuous.rfl : (volume : Measure ℝ) ≪ volume)
  simpa only [Function.comp_def,div_eq_mul_inv] using hAdd.comp hMul

/-- Transport any fixed angular a.e.-measurable circle field to
the actual native chart and its usual arclength support measure. -/
theorem CauchyLensEndpointAssemblyData.cell_aemeasurable_of_D8_angular
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    {β : Type*} [MeasurableSpace β] (f : ℂ → β)
    (a b ρ : ℝ) (upper : Bool)
    (hTip : E.chart.tip=d8CircleCenter a b upper)
    (hAxis : E.o=d8CircleRadial upper) (hRadius : E.ρ=ρ) :
    let γ := if upper then cauchyD8UpperCircle a b ρ else cauchyD8LowerCircle a b ρ
    AEMeasurable (fun θ : ℝ => f (γ θ))
      (ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))) →
    AEMeasurable (fun s : ℝ => f (E.point (.inl i) s))
      (volume.restrict (E.support (.inl i))) := by
  intro γ hf
  let θ (s : ℝ) := cauchyLensCircleCut E.α E.β i.val+s/E.ρ
  let I := Ioo 0 (E.cellLen i)
  let turn := Ico (0:ℝ) (2*Real.pi)
  have hQ : QuasiMeasurePreserving θ (volume.restrict I) (volume.restrict turn) := by
    apply (quasiMeasurePreserving_native_affine_angle _ _ E.ρ_pos).restrict
    intro s hs
    exact E.cell_parameter_mem_angular_turn i ⟨hs.1.le,hs.2⟩
  have hp : 0<ρ := hRadius ▸ E.ρ_pos
  have hρν : ENNReal.ofReal ρ ≠ 0 := by positivity
  have hM : AEMeasurable (fun t : ℝ => f (γ t)) (volume.restrict turn) :=
    hf.mono_ac (Measure.absolutelyContinuous_smul hρν)
  have hComp := hM.comp_quasiMeasurePreserving hQ
  have hMeasure : (volume : Measure ℝ).restrict I = volume.restrict (E.support (.inl i)) := by
    change (volume : Measure ℝ).restrict (Ioo 0 (E.cellLen i)) =
      volume.restrict (Icc 0 (E.cellLen i))
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hMeasure] at hComp
  refine hComp.congr (Filter.Eventually.of_forall fun s => ?_)
  change f (γ (θ s))=f (E.point (.inl i) s)
  apply congrArg f
  have H := E.cellPoint_eq_D8_circle_at_angular_parameter a b ρ s upper i hTip hAxis hRadius
  have hθ : θ s=cauchyLensCircleCut E.α E.β i.val+s/ρ := by simp only [θ,hRadius]
  rw [hθ]
  cases upper <;> exact H.symm

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.quasiMeasurePreserving_native_affine_angle
#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.cell_aemeasurable_of_D8_angular
