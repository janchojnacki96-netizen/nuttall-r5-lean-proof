import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitILensGlobalBlend
import Nuttall.DeficitIPhysicalChartInwardCollar
import Mathlib.Tactic

/-! Genuine height guards for the post-collar opened lips. A
horizontal-offset or blended lip has exactly its graph height.
Its central heights arise from the physical overlap axes, rather
than being put in a band by an extra separation assumption. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensGlobalBlend
open Nuttall.DeficitI.LensHorizontalOverlap

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
/-- The existing physical inward-ray derivative bound acts all
the way from zero depth to any interior axis parameter. -/
theorem PhysicalInwardRayData.inwardHeight_lower
    {γ v w : ℝ→ℂ} {A : ℂ} {σ T mx my V B t : ℝ}
    (D : PhysicalInwardRayData γ v w A σ T mx my V B)
    (ht : 0≤t) (htT : t<T) :
    my*t≤physicalInwardHeight γ A σ t := by
  let S := Ioo (-T) T
  let Y := physicalInwardHeight γ A σ
  have hY (x : ℝ) (hx : x∈S) :
      HasDerivAt Y (-σ*(v x).im) x := by
    have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D.deriv x hx)
    change HasDerivAt (fun y : ℝ => σ*(A.im-(γ y).im)) (-σ*(v x).im) x
    simpa only [Complex.imCLM_apply,Function.comp_def,mul_neg,neg_mul] using
      (H.const_sub A.im).const_mul σ
  have h0 : (0:ℝ)∈S := ⟨by linarith only [D.radius_pos],D.radius_pos⟩
  have hS : t∈S := ⟨by linarith only [D.radius_pos,ht],htT⟩
  have H := (convex_Ioo (-T) T).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hY x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hY x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hY x (interior_subset hx)).deriv]
      exact D.vertical x (interior_subset hx)) 0 h0 t hS ht
  have hzero : Y 0=0 := by simp [Y,physicalInwardHeight,D.anchor]
  simpa only [sub_zero,hzero] using H

/-- The central graph between actual chosen lower and upper
overlap heights lies in a fixed positive height band. This
applies to each horizontal lip and to the blended portions. -/
theorem actual_lens_axis_seams_height_band
    {q : Scales} {A B : ℂ} {Z W : ℂ→ℂ} {vU wU vL wL : ℝ→ℂ}
    {b TU TL mxU mxL BU BL yL yU : ℝ}
    (RU : PhysicalInwardRayData (fun t => Z (-(t:ℂ))) vU wU A 1 TU mxU q.my q.V BU)
    (RL : PhysicalInwardRayData (fun t => W (-(t:ℂ))) vL wL B (-1) TL mxL q.my q.V BL)
    (hA : A.im=b) (hB : B.im= -b)
    (hTU : q.t₁<TU) (hTL : q.t₁<TL)
    (hyL : yL∈axisHeights q W) (hyU : yU∈axisHeights q Z) :
    Icc yL yU ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀) := by
  obtain ⟨tL,htL,rfl⟩ := hyL
  obtain ⟨tU,htU,rfl⟩ := hyU
  have hloL : q.my*q.t₀≤q.my*tL := mul_le_mul_of_nonneg_left htL.1 q.my_pos.le
  have hloU : q.my*q.t₀≤q.my*tU := mul_le_mul_of_nonneg_left htU.1 q.my_pos.le
  have hL := RL.inwardHeight_lower (q.t₀_pos.le.trans htL.1) (htL.2.trans_lt hTL)
  have hU := RU.inwardHeight_lower (q.t₀_pos.le.trans htU.1) (htU.2.trans_lt hTU)
  simp only [physicalInwardHeight,hA,hB,one_mul,neg_one_mul] at hL hU
  intro y hy
  exact ⟨by linarith only [hL,hloL,hy.1],by linarith only [hU,hloU,hy.2]⟩

/-- All points of a genuine central joined lip with these seam
heights avoid both physical circles for the same small ρ. The
smoothing function changes only the real coordinate. -/
theorem actual_joined_lip_away_from_endpoint_circles
    {q : Scales} {A B : ℂ} {Z W : ℂ→ℂ} {vU wU vL wL : ℝ→ℂ}
    {b TU TL mxU mxL BU BL yL yU ρ l r s width y : ℝ} {χ x : ℝ→ℝ}
    (RU : PhysicalInwardRayData (fun t => Z (-(t:ℂ))) vU wU A 1 TU mxU q.my q.V BU)
    (RL : PhysicalInwardRayData (fun t => W (-(t:ℂ))) vL wL B (-1) TL mxL q.my q.V BL)
    (hA : A.im=b) (hB : B.im= -b)
    (hTU : q.t₁<TU) (hTL : q.t₁<TL)
    (hyL : yL∈axisHeights q W) (hyU : yU∈axisHeights q Z)
    (hρ : ρ<q.my*q.t₀) (hy : y∈Icc yL yU) (right : Bool) :
    let v := graphPoint (joinedPhysical l r s width ρ right χ x) y
    ρ<‖v-A‖ ∧ ρ<‖v-B‖ := by
  intro v
  have hyB := actual_lens_axis_seams_height_band RU RL hA hB hTU hTL hyL hyU hy
  have hv : v.im=y := by
    simp [v,graphPoint,Complex.add_im,Complex.mul_im]
  have hU := Complex.abs_im_le_norm (v-A)
  have hL := Complex.abs_im_le_norm (v-B)
  have hMargin : 0 < q.my*q.t₀ := mul_pos q.my_pos q.t₀_pos
  have hyTop : y-b≤0 := by linarith only [hyB.2,hMargin]
  have hyBot : 0≤y-(-b) := by linarith only [hyB.1,hMargin]
  rw [Complex.sub_im,hv,hA,abs_of_nonpos hyTop] at hU
  rw [Complex.sub_im,hv,hB,abs_of_nonneg hyBot] at hL
  exact ⟨lt_of_lt_of_le hρ (by linarith only [hyB.2,hU]),
    lt_of_lt_of_le hρ (by linarith only [hyB.1,hL])⟩

/-- Opposite actual inverse-chart lips, on the entire certified
model disk (ray, turn and parallel), cannot hit a circle of
smaller radius than b at the other physical tip. No derivative
or extra separation of the two lips is assumed here. -/
theorem actual_opposite_lip_chart_away_from_circle
    {q : Scales} {A B : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ b ρ : ℝ} {p : ℂ}
    (D : Chart q B F F₁ F₂ Z Z₁ σ) (hTips : 2*b≤‖A-B‖)
    (hDepth : q.V*q.S≤b) (hp : p∈closedBall (0:ℂ) q.S) (hρ : ρ<b) :
    ρ<‖Z p-A‖ := by
  have hS : 0≤q.S := q.t₀_pos.le.trans (q.t₀_lt_t₁.le.trans q.t₁_lt_S.le)
  have hpN : ‖p‖≤q.S := by simpa only [mem_closedBall,dist_zero_right] using hp
  have H := D.distortion 0 (mem_closedBall_self hS) p hp
  rw [D.zero,sub_zero] at H
  have hB : ‖Z p-B‖≤b :=
    H.trans ((mul_le_mul_of_nonneg_left hpN q.V_pos.le).trans hDepth)
  have hTri := norm_sub_le (A-Z p) (B-Z p)
  rw [sub_sub_sub_cancel_right,norm_sub_rev A (Z p),norm_sub_rev B (Z p)] at hTri
  exact lt_of_lt_of_le hρ (by linarith only [hTips,hTri,hB])

end

#print axioms Nuttall.DeficitI.PhysicalInwardRayData.inwardHeight_lower
#print axioms Nuttall.DeficitI.actual_lens_axis_seams_height_band
#print axioms Nuttall.DeficitI.actual_joined_lip_away_from_endpoint_circles
#print axioms Nuttall.DeficitI.actual_opposite_lip_chart_away_from_circle

end Nuttall.DeficitI
