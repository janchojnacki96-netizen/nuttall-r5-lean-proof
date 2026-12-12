import Nuttall.DeficitICauchyActualStoppedHSeamOffset

/-! At the true seam height, the active endpoint label is confined
between the two old rails. This checks the exterior offsets too,
rather than comparing only points already between the rails. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation

set_option autoImplicit false

/-- A point with an attained common-axis ordinate cannot be in the
tiny collar/turn model ball, for the explicit scale separation below. -/
theorem d8ActualEndpoint_axisChart_beyondTurn
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) {ρ : ℝ} {z : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hy : z.im∈axisHeights Q (E tip).chart.Z)
    (hz : d8ActualStoppedEndpointChartRegion E Q F tip z)
    (hTiny : Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀) :
    2*(Q.C₁*ρ) < ‖F tip z‖ := by
  let ζ := F tip z
  let Z := (E tip).chart.Z
  have h₁ : z∈closedBall (E tip).chart.tip Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hz.1.le
  have h₂ : ζ∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hz.2.le
  have hQ : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hZ : Z ζ=z := C.left z h₁ h₂
  have hZ₀ : Z 0=(E tip).chart.tip := C.zero
  obtain ⟨t,ht,hy⟩ := hy
  change (Z (-(t:ℂ))).im=z.im at hy
  have H := C.axisHeight_increment_closedModel (t := 0) (u := t)
    ⟨le_rfl,hQ.le⟩ ⟨Q.t₀_pos.le.trans ht.1,ht.2.trans Q.t₁_lt_S.le⟩
    (Q.t₀_pos.le.trans ht.1)
  change Q.my*(t-0) ≤ (-sideSign tip)*((Z (-(t:ℂ))).im-(Z (-((0:ℝ):ℂ))).im) at H
  rw [sub_zero,hy,Complex.ofReal_zero,neg_zero,hZ₀] at H
  have hYa : (-sideSign tip)*(z.im-(E tip).chart.tip.im) ≤
      |z.im-(E tip).chart.tip.im| := by
    cases tip
    · have hs : -(sideSign false)=1 := by norm_num [LensHorizontalOverlap.sideSign]
      rw [hs,one_mul]
      exact le_abs_self _
    · have hs : -(sideSign true)= -1 := by norm_num [LensHorizontalOverlap.sideSign]
      rw [hs,neg_one_mul]
      exact neg_le_abs _
  have hYb : |z.im-(E tip).chart.tip.im| ≤ ‖z-(E tip).chart.tip‖ := by
    rw [←Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have hD := C.distortion 0 (mem_closedBall_self hQ.le) ζ h₂
  change ‖Z ζ-Z 0‖≤Q.V*‖ζ-(0:ℂ)‖ at hD
  rw [hZ₀,hZ,sub_zero] at hD
  apply lt_of_not_ge
  intro hSmall
  exact (not_le_of_gt hTiny) ((mul_le_mul_of_nonneg_left ht.1 Q.my_pos.le).trans
    (H.trans (hYa.trans (hYb.trans (hD.trans (mul_le_mul_of_nonneg_left hSmall Q.V_pos.le))))))

end Nuttall.DeficitI
