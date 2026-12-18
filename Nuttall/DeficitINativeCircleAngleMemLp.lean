import Nuttall.DeficitINativeCircleAngleMeasurability
import Nuttall.DeficitICauchyLensEndpointOffContour
import Nuttall.DeficitID8RowNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Transport an actual circular-bank L² statement to its native
arclength support. Unlike nonsingularity, the exact affine scale
controls the quantitative integral when changing parameters. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory

set_option autoImplicit false

theorem measurePreserving_native_affine_angle (θ₀ ρ : ℝ) (hρ : 0<ρ) :
    MeasurePreserving (fun s : ℝ => θ₀+s/ρ) volume (ENNReal.ofReal ρ • volume) := by
  let f (s : ℝ) := s*ρ⁻¹
  let g (s : ℝ) := θ₀+s
  have hf : Measurable f := measurable_mul_const _
  have hg : MeasurePreserving g (volume : Measure ℝ) volume :=
    measurePreserving_add_left volume θ₀
  have hMul : (volume : Measure ℝ).map f=ENNReal.ofReal ρ • volume := by
    simpa only [f,inv_inv,abs_of_pos hρ] using Real.map_volume_mul_right (inv_ne_zero hρ.ne')
  have he : (fun s : ℝ => θ₀+s/ρ)=g∘f := by
    funext s
    simp only [Function.comp_def,f,g,div_eq_mul_inv]
  rw [he]
  refine ⟨hg.measurable.comp hf,?_⟩
  rw [← Measure.map_map hg.measurable hf,hMul,Measure.map_smul _ hg.measurable.aemeasurable,hg.map_eq]

set_option maxHeartbeats 900000 in
/-- A physical angular bank value in L² gives the same ToLp₂
row in L² on the literal native circle support. -/
theorem CauchyLensEndpointAssemblyData.cell_memLp_row_of_D8_angular
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (f : ℂ → Fin 2 → ℂ)
    (a b ρ : ℝ) (upper : Bool)
    (hTip : E.chart.tip=d8CircleCenter a b upper)
    (hAxis : E.o=d8CircleRadial upper) (hRadius : E.ρ=ρ) :
    let γ := if upper then cauchyD8UpperCircle a b ρ else cauchyD8LowerCircle a b ρ
    MemLp (fun θ : ℝ => f (γ θ)) 2
      (ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))) →
    let A := E.analyticSource (.inl i)
    MemLp (fun s : ℝ => (WithLp.toLp 2 (f (A.point s)) : D8Row)) 2
      (volume.restrict A.support) := by
  intro γ hMem A
  let θ (s : ℝ) := cauchyLensCircleCut E.α E.β i.val+s/E.ρ
  let I := Ioo 0 (E.cellLen i)
  let turn := Ico (0:ℝ) (2*Real.pi)
  have hMP : MeasurePreserving θ volume (ENNReal.ofReal E.ρ • volume) :=
    measurePreserving_native_affine_angle _ _ E.ρ_pos
  have hM : MemLp (fun t => f (γ t)) 2 ((ENNReal.ofReal E.ρ • volume).restrict turn) := by
    simpa only [Measure.restrict_smul,hRadius] using hMem
  have hPre := hM.comp_measurePreserving (hMP.restrict_preimage
    (show MeasurableSet turn from measurableSet_Ico))
  have hSub : I ⊆ θ ⁻¹' turn := by
    intro s hs
    exact E.cell_parameter_mem_angular_turn i ⟨hs.1.le,hs.2⟩
  have hCore := MeasureTheory.MemLp.mono_measure (Measure.restrict_mono_set volume hSub) hPre
  have hAS : A.support=E.support (.inl i) := E.analyticSource_support (.inl i)
  have hOpen : (volume : Measure ℝ).restrict I=volume.restrict A.support := by
    rw [hAS]
    change (volume : Measure ℝ).restrict (Ioo 0 (E.cellLen i)) =
      volume.restrict (Icc 0 (E.cellLen i))
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  rw [hOpen] at hCore
  have hfEq : (fun s : ℝ => f (γ (θ s))) =ᵐ[volume.restrict A.support]
      (fun s : ℝ => f (A.point s)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) A.support_measurable] with s hs
    have hs₀ : s∈E.support (.inl i) := hAS ▸ hs
    have hP : A.point s=E.point (.inl i) s := E.analyticSource_point (.inl i) hs₀
    have hC := E.cellPoint_eq_D8_circle_at_angular_parameter a b ρ s upper i hTip hAxis hRadius
    have hEq : θ s=cauchyLensCircleCut E.α E.β i.val+s/ρ := by simp only [θ,hRadius]
    change f (γ (θ s))=f (A.point s)
    rw [hP,hEq]
    apply congrArg f
    cases upper <;> exact hC.symm
  have hF : MemLp (fun s : ℝ => f (A.point s)) 2 (volume.restrict A.support) :=
    (memLp_congr_ae hfEq).1 hCore
  let J : (Fin 2 → ℂ) →L[ℂ] D8Row :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap
  exact J.comp_memLp' hF

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.measurePreserving_native_affine_angle
#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.cell_memLp_row_of_D8_angular
