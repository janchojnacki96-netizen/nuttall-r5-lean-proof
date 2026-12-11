import Nuttall.DeficitICauchyLensEndpointAssembly
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.LinearCombination

/-! Exact physical normal geometry on the native Fin 24 circles.
The geometric circle cells are counterclockwise; the orientation
sign of the contour and the bank sign occur in their product,
exactly as in the physical Cauchy kernel. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- At a fixed parameter of a circular patch, its physical
normal is a change of radius, not a change of angular origin. -/
theorem cauchyCirclePatch_normal_eq_change_radius
    (A u : ℂ) (ρ η s h : ℝ) :
    cauchyCirclePatch A u ρ η s+(h:ℂ)*Complex.I*cauchyCirclePatchVel u ρ η s=
      cauchyCirclePoint A u (ρ-h*η) (η*s/ρ) := by
  unfold cauchyCirclePatch cauchyCirclePatchVel cauchyCirclePoint
  simp only [circleMap_zero,Complex.ofReal_one,one_mul,Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination ((h:ℂ)*u*(η:ℂ)*Complex.exp (((η*s/ρ:ℝ):ℂ)*Complex.I))*Complex.I_sq

namespace CauchyLensEndpointAssemblyData

/-- Native Fin 24 cell with its original physical angle, not a
new parametrization of the circle. This is the argument of the
ordinary H-bank result on the literal full turn. -/
theorem cellPoint_eq_D8_circle_at_angular_parameter
    (E : CauchyLensEndpointAssemblyData) (a b ρ s : ℝ) (tip : Bool) (i : Fin 24)
    (htip : E.chart.tip=d8CircleCenter a b tip) (ho : E.o=d8CircleRadial tip)
    (hρ : E.ρ=ρ) :
    let θ := cauchyLensCircleCut E.α E.β i.val+s/ρ
    E.point (.inl i) s=(if tip then cauchyD8UpperCircle a b ρ θ else cauchyD8LowerCircle a b ρ θ) := by
  intro θ
  change E.cellPoint i s=_
  rw [cellPoint,cauchyLensCircleCellPatch_angular,htip,ho,hρ]
  cases tip <;> rfl

/-- The physical D normal at a native cell has the same angular
coordinate at the signed offset radius. Its h is the actual
arclength normal distance, not an angular increment. -/
theorem cell_normal_eq_change_radius
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (s h ε τ : ℝ) :
    E.point (.inl i) s+(((ε*τ)*h:ℝ):ℂ)*Complex.I*E.velocity (.inl i) s=
      cauchyCirclePoint E.chart.tip E.o (E.ρ-(ε*τ)*h)
        (cauchyLensCircleCut E.α E.β i.val+s/E.ρ) := by
  change E.cellPoint i s+(((ε*τ)*h:ℝ):ℂ)*Complex.I*E.cellVel i s=_
  rw [cellPoint,cellVel,cauchyLensCircleCellPatch,cauchyCirclePatch_normal_eq_change_radius,
    mul_one,one_mul,cauchyLensCircleCellRadial,cauchyCirclePoint_rotate]

/-- Exact radius in the native physical normal convention. -/
theorem cell_normal_norm_sub_center
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (s h ε τ : ℝ) :
    ‖(E.point (.inl i) s+(((ε*τ)*h:ℝ):ℂ)*Complex.I*E.velocity (.inl i) s)-E.chart.tip‖=
      |E.ρ-(ε*τ)*h| := by
  rw [E.cell_normal_eq_change_radius]
  simp only [cauchyCirclePoint,add_sub_cancel_left,norm_mul,E.o_unit,one_mul,norm_circleMap_zero]

/-- The actual physical normal approaches the selected geometric
side in its *within* filter as h decreases to zero. This has no
operator, square-integrability or exceptional-node assumption. -/
theorem cell_normal_tendsto_within
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (s ε τ : ℝ)
    (hσ : ε*τ=1 ∨ ε*τ= -1) :
    let p := E.point (.inl i) s
    let v := E.velocity (.inl i) s
    let Z := fun h : ℝ => p+(((ε*τ)*h:ℝ):ℂ)*Complex.I*v
    let side : Set ℂ := if ε*τ=1 then {z | ‖z-E.chart.tip‖<E.ρ} else {z | E.ρ<‖z-E.chart.tip‖}
    Tendsto Z (𝓝[>] (0:ℝ)) (𝓝[side] p) := by
  intro p v Z side
  have hC : Continuous Z := by
    unfold Z
    fun_prop
  have h0 : Z 0=p := by simp [Z]
  have hTo : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 p) := by
    rw [←h0]
    exact (hC.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTo ?_
  have hPos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0<h :=
    self_mem_nhdsWithin
  have hLt : ∀ᶠ h in 𝓝[>] (0:ℝ), h<E.ρ :=
    nhdsWithin_le_nhds (Iio_mem_nhds E.ρ_pos)
  filter_upwards [hPos,hLt] with h hp hh
  have hRad : ‖Z h-E.chart.tip‖=|E.ρ-(ε*τ)*h| := E.cell_normal_norm_sub_center i s h ε τ
  rcases hσ with hσ|hσ
  · change Z h∈(if ε*τ=1 then {z | ‖z-E.chart.tip‖<E.ρ} else {z | E.ρ<‖z-E.chart.tip‖})
    rw [if_pos hσ]
    change ‖Z h-E.chart.tip‖<E.ρ
    rw [hRad,hσ,one_mul,abs_of_pos (sub_pos.mpr hh)]
    linarith only [hp]
  · have hne : ε*τ≠1 := hσ.trans_ne (by norm_num)
    change Z h∈(if ε*τ=1 then {z | ‖z-E.chart.tip‖<E.ρ} else {z | E.ρ<‖z-E.chart.tip‖})
    rw [if_neg hne]
    change E.ρ<‖Z h-E.chart.tip‖
    rw [hRad,hσ,neg_one_mul,sub_neg_eq_add,abs_of_pos (add_pos E.ρ_pos hp)]
    linarith only [hp]

/-- Feed ordinary whole-side limits into the exact native normal
target. They are not inferred from the ordinary banks being L².
The same limit also applies to every smaller one-sided sector by
restriction of the within filter. -/
theorem cell_H_normal_of_whole_side_limits
    {V : Type*} [TopologicalSpace V]
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (s ε τ : ℝ)
    (hσ : ε*τ=1 ∨ ε*τ= -1) {H : ℂ→V} {Hin Hout : V}
    (hi : Tendsto H (𝓝[{z | ‖z-E.chart.tip‖<E.ρ}] (E.point (.inl i) s)) (𝓝 Hin))
    (ho : Tendsto H (𝓝[{z | E.ρ<‖z-E.chart.tip‖}] (E.point (.inl i) s)) (𝓝 Hout)) :
    Tendsto (fun h : ℝ => H (E.point (.inl i) s+(((ε*τ)*h:ℝ):ℂ)*Complex.I*E.velocity (.inl i) s))
      (𝓝[>] (0:ℝ)) (𝓝 (if ε*τ=1 then Hin else Hout)) := by
  have HZ := E.cell_normal_tendsto_within i s ε τ hσ
  rcases hσ with hσ|hσ
  · rw [if_pos hσ]
    exact hi.comp (by simpa only [if_pos hσ] using HZ)
  · have hne : ε*τ≠1 := hσ.trans_ne (by norm_num)
    rw [if_neg hne]
    exact ho.comp (by simpa only [if_neg hne] using HZ)

end CauchyLensEndpointAssemblyData

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.cauchyCirclePatch_normal_eq_change_radius
#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.cellPoint_eq_D8_circle_at_angular_parameter
#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.cell_normal_norm_sub_center
#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.cell_H_normal_of_whole_side_limits
