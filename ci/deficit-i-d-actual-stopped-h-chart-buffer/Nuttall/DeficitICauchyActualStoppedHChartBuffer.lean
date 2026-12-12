import Nuttall.DeficitICauchyActualStoppedH

/-! A nontrivial endpoint lens label cannot reach an artificial
boundary of the strict physical chart. The support stays inside the
old radius t₁ and the physical radius V*t₁. The stop is the same
native retained waist, not a new clipped piece of the contour. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensPhysicalOrientation

set_option autoImplicit false

/-- The same signed vertical inequality used in the axis strip also
holds along the full available model interval. -/
theorem LensCommonCollar.Chart.axisHeight_increment_closedModel
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ t u : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ)
    (ht : t ∈ Icc 0 q.S) (hu : u ∈ Icc 0 q.S) (htu : t ≤ u) :
    q.my*(u-t) ≤ (-σ)*((Z (-(u:ℂ))).im-(Z (-(t:ℂ))).im) := by
  let g : ℝ → ℝ := fun x => (-σ)*(Z (-(x:ℂ))).im
  have hp {x : ℝ} (hx : x ∈ Icc 0 q.S) :
      -(x:ℂ) ∈ closedBall (0:ℂ) q.S := by
    simpa only [mem_closedBall, dist_zero_right, norm_neg, Complex.norm_of_nonneg hx.1] using hx.2
  have hG (x : ℝ) (hx : x ∈ Icc 0 q.S) :
      HasDerivAt g (σ*(Z₁ (-(x:ℂ))).im) x := by
    have hR : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 x := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
    have H := (D.inverse _ (hp hx)).1.comp x hR.neg
    have Hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x H
    have Hs : HasDerivAt (fun z : ℝ => (Z (-(z:ℂ))).im) (-(Z₁ (-(x:ℂ))).im) x := by
      simpa only [Function.comp_def, Complex.imCLM_apply, Pi.neg_apply,
        mul_neg, mul_one, Complex.neg_im] using Hi
    simpa only [g, neg_mul_neg] using Hs.const_mul (-σ)
  have hMin (x : ℝ) (hx : x ∈ interior (Icc 0 q.S)) : q.my ≤ deriv g x := by
    have h : x ∈ Icc 0 q.S := interior_subset hx
    rw [(hG x h).deriv]
    exact D.vertical (hp h)
  have H := (convex_Icc (0:ℝ) q.S).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    hMin t ht u hu htu
  simpa only [g, mul_sub] using H

/-- At all model radii past the turn, any active lens label lies
in the strict horizontal strip, including the negative-axis points
(where the numerical label is irrelevant but its bound is valid). -/
theorem endpoint_activeProfile_re_neg_abs_im_lt
    {ρ c₁ C₁ : ℝ} (hρ : 0<ρ) (hc : 0<c₁) (hSmall : 2*c₁≤C₁)
    (tip : Bool) {ζ : ℂ} (hRad : 2*(C₁*ρ)≤‖ζ‖)
    (hActive : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ c₁ C₁) ζ ≠ none) :
    ζ.re<0 ∧ |ζ.im|<c₁*ρ := by
  have hC : 0<C₁ := by linarith only [hc,hSmall]
  have hRe : ζ.re<0 := by
    by_contra! hh
    have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hh)
    have hα : Real.pi/2 ≤ Real.pi-Real.arcsin (c₁*ρ/‖ζ‖) := by
      linarith only [Real.arcsin_le_pi_div_two (c₁*ρ/‖ζ‖)]
    have hn : ¬ Real.pi-Real.arcsin (c₁*ρ/‖ζ‖)<ζ.arg := not_lt_of_ge (ha.2.trans hα)
    have hp : ¬ ζ.arg< -(Real.pi-Real.arcsin (c₁*ρ/‖ζ‖)) :=
      not_lt_of_ge ((neg_le_neg hα).trans ha.1)
    apply hActive
    simp only [endpointTwoLipAngularRegion,
      lensTurnAngleAtSq_horizontal_end (mul_pos hC hρ) hRad,if_neg hn,if_neg hp]
  refine ⟨hRe,?_⟩
  by_cases hIm : ζ.im=0
  · rw [hIm,abs_zero]
    exact mul_pos hc hρ
  rw [endpointTwoLipAngularRegion_profile_horizontal hρ hc hSmall tip hRad hRe hIm] at hActive
  unfold endpointHorizontalStripRegion at hActive
  by_cases hP : 0<ζ.im ∧ ζ.im<c₁*ρ
  · simpa only [abs_of_pos hP.1] using hP.2
  by_cases hN : -(c₁*ρ)<ζ.im ∧ ζ.im<0
  · rw [abs_of_neg hN.2]
    linarith only [hN.1]
  exact (hActive (by simp only [if_neg hP,if_neg hN])).elim

set_option maxHeartbeats 900000 in
/-- The exact admitted chart labels satisfy a uniform-in-ρ buffer
to the two chart boundaries. The margins on ρ are explicit,
positive and use only the fixed chart data. -/
theorem d8ActualStoppedEndpoint_activeLabel_in_chart_buffer
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) {ρ : ℝ} {z : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : ρ ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ ≤ (Q.t₁-Q.t₀)/2)
    (hy : if tip then d8ActualStoppedLensSeam E Q true < z.im
          else z.im < d8ActualStoppedLensSeam E Q false)
    (hz : d8ActualStoppedEndpointChartRegion E Q F tip z)
    (hActive : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z) ≠ none) :
    ‖F tip z‖<Q.t₁ ∧ ‖z-(E tip).chart.tip‖ ≤ Q.V*Q.t₁ := by
  let ζ := F tip z
  let Z := (E tip).chart.Z
  let w := d8AxisFixedWidth Q
  have hz1 : ‖z-(E tip).chart.tip‖ < Q.R := hz.1
  have hz2 : ‖ζ‖ < Q.S := hz.2
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hZeta : ζ ∈ closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hz2.le
  have hZv : Z ζ=z := C.left z (by simpa only [mem_closedBall,dist_eq_norm] using hz1.le) hZeta
  have hEqFalse : -LensHorizontalOverlap.sideSign false = (1:ℝ) := by
    norm_num [LensHorizontalOverlap.sideSign]
  have hEqTrue : -LensHorizontalOverlap.sideSign true = (-1:ℝ) := by
    norm_num [LensHorizontalOverlap.sideSign]
  have hY : (-LensHorizontalOverlap.sideSign tip)*(z.im-(Z (-(Q.t₀:ℂ))).im) < w := by
    cases tip
    · have hy' : z.im < ((E false).chart.Z (-(Q.t₀:ℂ))).im+w := hy
      rw [hEqFalse,one_mul]
      change z.im < (Z (-(Q.t₀:ℂ))).im+w at hy'
      linarith only [hy']
    · have hy' : -((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im-w < z.im := hy
      rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg] at hy'
      rw [hEqTrue,neg_one_mul]
      change (Z (-(Q.t₀:ℂ))).im-w < z.im at hy'
      linarith only [hy']
  have hNorm : ‖ζ‖ < Q.t₁ := by
    by_contra! hFar
    have hLow : Q.lower ≤ Q.t₁ := by
      unfold Scales.lower
      linarith only [Q.t₀_pos,Q.t₀_lt_t₁]
    have hRad : 2*(Q.C₁*ρ)≤‖ζ‖ := (Q.transition_radius hρ).trans (hLow.trans hFar)
    obtain ⟨hRe,hIm⟩ := endpoint_activeProfile_re_neg_abs_im_lt hρ.1 Q.c₁_pos hSmall
      tip hRad hActive
    let t := -ζ.re
    have ht₀ : 0<t := neg_pos.mpr hRe
    have hReN : t=|ζ.re| := (abs_of_neg hRe).symm
    have htS : t≤Q.S := by rw [hReN]; exact (Complex.abs_re_le_norm ζ).trans hz2.le
    have hζdecomp : ‖ζ‖ ≤ t+|ζ.im| := by
      calc
        ‖ζ‖=‖(ζ.re:ℂ)+(ζ.im:ℂ)*I‖ := congrArg norm (Complex.re_add_im ζ).symm
        _ ≤ ‖(ζ.re:ℂ)‖+‖(ζ.im:ℂ)*I‖ := norm_add_le _ _
        _ = t+|ζ.im| := by simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,hReN]
    have hT : (Q.t₀+Q.t₁)/2 ≤ t := by linarith only [hζdecomp,hFar,hIm,hWidth]
    have ht : -(t:ℂ) ∈ closedBall (0:ℂ) Q.S := by
      simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht₀.le] using htS
    have hRef : ‖ζ-(-(t:ℂ))‖=|ζ.im| := by
      have he : ζ-(-(t:ℂ))=(ζ.im:ℂ)*I := by
        apply Complex.ext <;> simp [t, Complex.mul_re, Complex.mul_im]
      simp only [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have hCl := C.distortion (-(t:ℂ)) ht ζ hZeta
    change ‖Z ζ-Z (-(t:ℂ))‖ ≤ Q.V*‖ζ-(-(t:ℂ))‖ at hCl
    rw [hZv,hRef] at hCl
    have hErr : |z.im-(Z (-(t:ℂ))).im| ≤ Q.V*(Q.c₁*ρ) := by
      rw [←Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hCl.trans (mul_le_mul_of_nonneg_left hIm.le Q.V_pos.le))
    have hInc := C.axisHeight_increment_closedModel
      (t := Q.t₀) (u := t)
      ⟨Q.t₀_pos.le,Q.t₀_lt_t₁.le.trans Q.t₁_lt_S.le⟩ ⟨ht₀.le,htS⟩
      (by linarith only [hT,Q.t₀_lt_t₁])
    have hBase : 4*w ≤ Q.my*(t-Q.t₀) := by
      have H := mul_le_mul_of_nonneg_left
        (show (Q.t₁-Q.t₀)/2≤t-Q.t₀ by linarith only [hT]) Q.my_pos.le
      dsimp only [w,d8AxisFixedWidth,d8AxisHeightSlack]
      nlinarith only [H]
    change Q.my*(t-Q.t₀) ≤ (-LensHorizontalOverlap.sideSign tip)*((Z (-(t:ℂ))).im-(Z (-(Q.t₀:ℂ))).im) at hInc
    change Q.V*(Q.c₁*ρ) ≤ w at hPad
    have hw : 0<w := (d8AxisFixedWidth_admissible Q).1
    cases tip
    · rw [hEqFalse,one_mul] at hInc hY
      linarith only [hInc,hY,hBase,hPad,(abs_le.mp hErr).1,hw]
    · rw [hEqTrue,neg_one_mul] at hInc hY
      linarith only [hInc,hY,hBase,hPad,(abs_le.mp hErr).2,hw]
  have hDist := C.distortion 0 (mem_closedBall_self hS.le) ζ hZeta
  change ‖Z ζ-Z 0‖ ≤ Q.V*‖ζ-0‖ at hDist
  have hZ₀ : Z 0=(E tip).chart.tip := C.zero
  rw [hZ₀,hZv,sub_zero] at hDist
  exact ⟨hNorm,hDist.trans (mul_le_mul_of_nonneg_left hNorm.le Q.V_pos.le)⟩

end Nuttall.DeficitI
