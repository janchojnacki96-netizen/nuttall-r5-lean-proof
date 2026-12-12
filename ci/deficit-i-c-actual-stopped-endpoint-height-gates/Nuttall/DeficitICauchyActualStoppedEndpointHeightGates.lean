import Nuttall.DeficitICauchyActualStoppedHChartBuffer
import Nuttall.DeficitICauchyActualParallelFixedWindowStop

/-! The true endpoint germ inputs on the short collar/turn radius
and on the clipped old parallel. The parallel stop is exactly
the attained native seam, not an independent chosen height. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap

set_option autoImplicit false

theorem d8ActualShortModel_strict_endpoint_band
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (tip : Bool) {F F₁ F₂ Z₁ : ℂ→ℂ}
    (C : Chart Q (E tip).chart.tip F F₁ F₂ (E tip).chart.Z Z₁ (sideSign tip))
    {ρ : ℝ} (hρ : ρ∈Ioc 0 Q.ρmax)
    (hClear : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    {l : ℂ} (hRadius : ‖l‖≤2*(Q.C₁*ρ)) :
    ‖l‖<Q.S ∧
      (if tip then d8ActualStoppedLensSeam E Q true<((E tip).chart.Z l).im
       else ((E tip).chart.Z l).im<d8ActualStoppedLensSeam E Q false) := by
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hLow : Q.lower<Q.S := by
    unfold Scales.lower
    linarith only [Q.t₀_pos,Q.t₀_lt_t₁,Q.t₁_lt_S]
  have hl : ‖l‖<Q.S := (hRadius.trans (Q.transition_radius hρ)).trans_lt hLow
  have hL : l∈closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hl.le
  have hA := C.axisHeight_increment_closedModel (t:=0) (u:=Q.t₀)
    ⟨le_rfl,hS.le⟩ ⟨Q.t₀_pos.le,(Q.t₀_lt_t₁.trans Q.t₁_lt_S).le⟩ Q.t₀_pos.le
  simp only [Complex.ofReal_zero,neg_zero,C.zero,sub_zero] at hA
  have hZ := C.distortion 0 (mem_closedBall_self hS.le) l hL
  rw [C.zero,sub_zero] at hZ
  have hM : ‖(E tip).chart.Z l-(E tip).chart.tip‖<Q.my*Q.t₀ :=
    hZ.trans_lt ((mul_le_mul_of_nonneg_left hRadius Q.V_pos.le).trans_lt hClear)
  have hI := (Complex.abs_im_le_norm ((E tip).chart.Z l-(E tip).chart.tip)).trans_lt hM
  rw [Complex.sub_im] at hI
  have hW : 0<d8AxisFixedWidth Q := (d8AxisFixedWidth_admissible Q).1
  refine ⟨hl,?_⟩
  cases tip
  · simp only [show sideSign false=(-1:ℝ) by simp [sideSign],neg_neg,one_mul] at hA
    change ((E false).chart.Z l).im <
      ((E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q
    linarith only [hA,(abs_lt.mp hI).2,hW]
  · simp only [show sideSign true=(1:ℝ) by simp [sideSign],neg_one_mul] at hA
    change -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im)-d8AxisFixedWidth Q
      < ((E true).chart.Z l).im
    rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg]
    linarith only [hA,(abs_lt.mp hI).1,hW]

theorem d8ActualClippedParallel_strict_endpoint_band
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (tip right : Bool) {F F₁ F₂ Z₁ : ℂ→ℂ}
    (C : Chart Q (E tip).chart.tip F F₁ F₂ (E tip).chart.Z Z₁ (sideSign tip))
    {ρ stop t : ℝ} (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hStop : stop<Q.upper) (ht₀ : 2*(Q.C₁*ρ)≤t) (ht : t<stop)
    (hStopHeight : ((E tip).chart.Z
      (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) stop)).im=d8ActualStoppedLensSeam E Q tip) :
    let l := lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) t
    ‖l‖<Q.S ∧
      (if tip then d8ActualStoppedLensSeam E Q true<((E tip).chart.Z l).im
       else ((E tip).chart.Z l).im<d8ActualStoppedLensSeam E Q false) := by
  intro l
  have hU : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hM := d8ActualParallel_inwardHeight_strictMono C hρ hSmall right
    ⟨ht₀,ht.le.trans hStop.le⟩ ⟨ht₀.trans ht.le,hStop.le⟩ ht
  change -sideSign tip * ((E tip).chart.Z l).im <
    -sideSign tip * ((E tip).chart.Z
      (lensHorizontal (Q.c₁ * ρ) (endpointLensUpper tip right) stop)).im at hM
  rw [hStopHeight] at hM
  have hm := mul_pos Q.c₁_pos hρ.1
  have H := mul_le_mul_of_nonneg_right hSmall hρ.1.le
  have hmt : Q.c₁*ρ<t := by nlinarith only [H,hm,ht₀]
  have hl : ‖l‖<Q.S := by
    change ‖lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) t‖<Q.S
    rw [←lensBeta_polar_eq_horizontal _ _ (endpointLensUpper tip right) hm.le hmt,
      lensPoint_norm t (endpointLensUpper tip right) _ (hm.trans hmt).le]
    exact ht.trans (hStop.trans hU)
  refine ⟨hl,?_⟩
  cases tip
  · simpa [l,sideSign] using hM
  · have he : sideSign true=(1:ℝ) := by simp [sideSign]
    simp only [he,neg_one_mul] at hM
    exact neg_lt_neg_iff.mp hM

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualShortModel_strict_endpoint_band
#print axioms Nuttall.DeficitI.d8ActualClippedParallel_strict_endpoint_band
