import Nuttall.DeficitICauchyActualStoppedHChartBuffer

/-! A label changed by the endpoint chart near the fixed splice can
only occur in a narrow real offset from the *same* curved cut.
Use the actual inverse and the monotone inward-axis coordinate;
no global real-height monotonicity of the angular turn is assumed. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation

set_option autoImplicit false

theorem LensCommonCollar.Chart.endpoint_horizontal_offset_bound
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0:ℂ) Q.S) (hRe : ζ.re ≤ 0)
    {t μ : ℝ} (ht : t ∈ Icc 0 Q.S) (hIm : |ζ.im| ≤ μ)
    (hy : (Z ζ).im=(Z (-(t:ℂ))).im) :
    ‖Z ζ-Z (-(t:ℂ))‖ ≤ Q.V*μ+Q.V*((Q.V*μ)/Q.my) := by
  let s := -ζ.re
  have hs₀ : 0 ≤ s := neg_nonneg.mpr hRe
  have hsR : s = |ζ.re| := (abs_of_nonpos hRe).symm
  have hs : s ∈ Icc 0 Q.S := by
    refine ⟨hs₀,?_⟩
    rw [hsR]
    exact (Complex.abs_re_le_norm ζ).trans
      (by simpa only [mem_closedBall,dist_zero_right] using hζ)
  have hm (x : ℝ) (hx : x∈Icc 0 Q.S) : -(x:ℂ) ∈ closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hx.1] using hx.2
  have hProj : ‖ζ-(-(s:ℂ))‖=|ζ.im| := by
    have he : ζ-(-(s:ℂ))=(ζ.im:ℂ)*I := by
      apply Complex.ext <;> simp [s, Complex.mul_re, Complex.mul_im]
    simp only [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hFirst : ‖Z ζ-Z (-(s:ℂ))‖ ≤ Q.V*μ := by
    have h := C.distortion (-(s:ℂ)) (hm s hs) ζ hζ
    rw [hProj] at h
    exact h.trans (mul_le_mul_of_nonneg_left hIm Q.V_pos.le)
  have hY : |(Z (-(t:ℂ))).im-(Z (-(s:ℂ))).im| ≤ Q.V*μ := by
    rw [←hy,←Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hFirst
  have hTime : |t-s| ≤ (Q.V*μ)/Q.my := by
    apply (le_div_iff₀ Q.my_pos).mpr
    rcases le_total s t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),mul_comm (t-s)]
      have H := C.axisHeight_increment_closedModel hs ht h
      rcases C.sign with hσ | hσ <;> rw [hσ] at H <;>
        linarith only [H,(abs_le.mp hY).1,(abs_le.mp hY).2]
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,mul_comm (s-t)]
      have H := C.axisHeight_increment_closedModel ht hs h
      rcases C.sign with hσ | hσ <;> rw [hσ] at H <;>
        linarith only [H,(abs_le.mp hY).1,(abs_le.mp hY).2]
  have hSeg : ‖-(t:ℂ)-(-(s:ℂ))‖=|t-s| := by
    have H : -(t:ℂ)-(-(s:ℂ))=-((t-s:ℝ):ℂ) := by push_cast; ring
    simp only [H,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  have hSecond := C.distortion (-(s:ℂ)) (hm s hs) (-(t:ℂ)) (hm t ht)
  rw [hSeg] at hSecond
  calc
    _ ≤ ‖Z ζ-Z (-(s:ℂ))‖+‖Z (-(s:ℂ))-Z (-(t:ℂ))‖ := by
      simpa only [dist_eq_norm] using dist_triangle (Z ζ) (Z (-(s:ℂ))) (Z (-(t:ℂ)))
    _ ≤ _ := add_le_add hFirst
      ((le_of_eq (norm_sub_rev _ _)).trans
        (hSecond.trans (mul_le_mul_of_nonneg_left hTime Q.V_pos.le)))

/-- The bounded offset is relative to the actual K abscissa at a
height attained by the same inward chart. The row/source is not
needed to make the geometric comparison. -/
theorem d8ActualEndpoint_activeHorizontalLabel_strip_offset
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (χ : ℝ → ℝ) (tip : Bool) {ρ : ℝ} {z : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hχ : ∀ t ∈ Icc Q.t₀ Q.t₁,
      graphPoint χ ((E tip).chart.Z (-(t:ℂ))).im=(E tip).chart.Z (-(t:ℂ)))
    (hy : z.im∈axisHeights Q (E tip).chart.Z)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hz : d8ActualStoppedEndpointChartRegion E Q F tip z)
    (hRad : 2*(Q.C₁*ρ) ≤ ‖F tip z‖)
    (hActive : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z) ≠ none) :
    |z.re-χ z.im| ≤ Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my) := by
  let Z := (E tip).chart.Z
  obtain ⟨t,ht,hte⟩ := hy
  change (Z (-(t:ℂ))).im=z.im at hte
  have hr := endpoint_activeProfile_re_neg_abs_im_lt hρ Q.c₁_pos hSmall tip hRad hActive
  have h₁ : z∈closedBall (E tip).chart.tip Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hz.1.le
  have h₂ : F tip z∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hz.2.le
  have hZ : Z (F tip z)=z := C.left z h₁ h₂
  have hY : (Z (F tip z)).im=(Z (-(t:ℂ))).im := by rw [hZ]; exact hte.symm
  have h := C.endpoint_horizontal_offset_bound h₂ hr.1.le
    ⟨Q.t₀_pos.le.trans ht.1,ht.2.trans Q.t₁_lt_S.le⟩ hr.2.le hY
  change ‖Z (F tip z)-Z (-(t:ℂ))‖ ≤ Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my) at h
  rw [hZ] at h
  have hG : (Z (-(t:ℂ))).re=χ z.im := by
    have H := (congrArg Complex.re (hχ t ht)).symm
    change (Z (-(t:ℂ))).re = (graphPoint χ ((Z (-(t:ℂ))).im)).re at H
    simpa [graphPoint,Complex.mul_re,hte] using H
  calc
    _ = |(z-Z (-(t:ℂ))).re| := by rw [Complex.sub_re,hG]
    _ ≤ _ := (Complex.abs_re_le_norm _).trans h

end Nuttall.DeficitI
