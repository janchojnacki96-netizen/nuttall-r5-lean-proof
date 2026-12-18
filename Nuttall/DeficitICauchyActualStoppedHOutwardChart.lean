import Nuttall.DeficitICauchyActualStoppedH

/-! The true physical outward vertical ray stays outside either lens in
its endpoint chart. The proof uses the actual signed inverse tangent
and the 1/8 linearization, not a graph representation of the turn. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensEndpointAngles
open scoped ComplexConjugate

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
theorem LensCommonCollar.Chart.inverse_linear_error_from_tip
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ σ) {ζ : ℂ}
    (hζ : ζ∈closedBall (0:ℂ) Q.S) :
    ‖Z ζ-A-Z₁ 0*ζ‖ ≤ (‖Z₁ 0‖/8)*‖ζ‖ := by
  let g : ℂ → ℂ := fun z => Z z-Z₁ 0*z
  have hDiff (x : ℂ) (hx : x∈closedBall (0:ℂ) Q.S) :
      HasDerivAt g (Z₁ x-Z₁ 0) x := by
    have L : HasDerivAt (fun y : ℂ => Z₁ 0*y) (Z₁ 0) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (Z₁ 0))
    change HasDerivAt (Z - fun y : ℂ => Z₁ 0*y) (Z₁ x-Z₁ 0) x
    exact ((D.inverse x hx).1).sub L
  have hQ : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have H := (convex_closedBall (0:ℂ) Q.S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hDiff x hx).hasDerivWithinAt)
    (fun x hx => D.relativeFirst x hx) (mem_closedBall_self hQ.le) hζ
  have hForm : g ζ-g 0=Z ζ-A-Z₁ 0*ζ := by simp only [g,D.zero,mul_zero,sub_zero] <;> ring
  simpa only [hForm,sub_zero] using H

set_option maxHeartbeats 650000 in
/-- Once an outward physical point is admitted by its chart, the
forward image has strictly positive real projection, with explicit
distortion 5/16. The radius bound is on the chart image, not on the
whole affine ray. -/
theorem LensCommonCollar.Chart.outward_vertical_forward_re
    {Q : Scales} {A z : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool} {t : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ (LensHorizontalOverlap.sideSign tip))
    (ht : 0<t) (hZ : z-A=((LensHorizontalOverlap.sideSign tip*t:ℝ):ℂ)*I)
    (hz : z∈closedBall A Q.R) (hModel : F z∈closedBall (0:ℂ) Q.S) :
    (5/16:ℝ)*‖F z‖ ≤ (F z).re ∧ 0<(F z).re := by
  let a := Z₁ 0
  let ζ := F z
  let e := z-A-a*ζ
  have ha : 0<‖a‖ := by
    have H : Q.my ≤ 3*‖a‖/8 := D.verticalTarget
    linarith only [H,Q.my_pos]
  have hb : ‖a‖/2 ≤ LensHorizontalOverlap.sideSign tip*a.im := D.centerVertical
  have hBack : Z ζ=z := D.left z hz hModel
  have hE : ‖e‖ ≤ (‖a‖/8)*‖ζ‖ := by
    have H := D.inverse_linear_error_from_tip (ζ := ζ) hModel
    rw [hBack] at H
    exact H
  have hLen : ‖z-A‖ = t := by
    rw [hZ]
    cases tip <;> simp [LensHorizontalOverlap.sideSign,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hEq : z-A=a*ζ+e := by dsimp only [e]; ring
  have hT : ‖a‖*‖ζ‖≤t+‖e‖ := by
    have h := norm_sub_le (z-A) e
    have hDiff : z-A-e=a*ζ := by rw [hEq]; ring
    rw [hDiff,norm_mul,hLen] at h
    exact h
  have hLower : (7/8:ℝ)*‖a‖*‖ζ‖≤t := by linarith only [hT,hE]
  have hScale : (7/16:ℝ)*‖a‖^2*‖ζ‖≤(‖a‖/2)*t := by
    nlinarith only [mul_le_mul_of_nonneg_right hLower (show 0≤‖a‖/2 by positivity)]
  have hDot : (conj a*(z-A)).re = (LensHorizontalOverlap.sideSign tip*a.im)*t := by
    rw [hZ]
    simp [Complex.mul_re,Complex.mul_im] <;> ring
  have hDot' : ‖a‖^2*ζ.re+(conj a*e).re=(LensHorizontalOverlap.sideSign tip*a.im)*t := by
    have h := hDot
    rw [hEq,mul_add,Complex.add_re] at h
    have hA : (conj a*(a*ζ)).re=‖a‖^2*ζ.re := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring
    rwa [hA] at h
  have hBound : (conj a*e).re ≤ (1/8:ℝ)*‖a‖^2*‖ζ‖ := by
    have h₁ := (le_abs_self (conj a*e).re).trans (Complex.abs_re_le_norm (conj a*e))
    rw [norm_mul,Complex.norm_conj] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hE ha.le
    nlinarith only [h₁,h₂]
  have hSquare : (5/16:ℝ)*‖ζ‖*‖a‖^2 ≤ ζ.re*‖a‖^2 := by
    have hPos := mul_le_mul_of_nonneg_right hb ht.le
    nlinarith only [hScale,hPos,hDot',hBound]
  have hProjection : (5/16:ℝ)*‖ζ‖ ≤ ζ.re := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ha)).mp
    rw [mul_comm (‖a‖^2) ((5/16:ℝ)*‖ζ‖),mul_comm (‖a‖^2) ζ.re]
    exact hSquare
  have hne : ζ≠0 := by
    intro he
    have hz0 : z=A := by rw [he,D.zero] at hBack; exact hBack.symm
    rw [hz0,sub_self,norm_zero] at hLen
    exact ht.ne' hLen.symm
  exact ⟨hProjection,(mul_pos (by norm_num) (norm_pos_iff.mpr hne)).trans_le hProjection⟩

theorem endpointTwoLipAngularRegion_none_of_re_nonneg
    {ρ c₁ C₁ : ℝ} (hρ : 0<ρ) (hc : 0<c₁) (hSmall : 2*c₁≤C₁)
    (tip : Bool) {ζ : ℂ} (hRe : 0≤ζ.re) :
    endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ c₁ C₁) ζ=none := by
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hRe)
  have hC : 0<C₁ := by linarith only [hc,hSmall]
  have hd : 0<C₁*ρ := mul_pos hC hρ
  by_cases hRadius : ‖ζ‖ ≤ C₁*ρ
  · rw [endpointTwoLipAngularRegion_profile_collar hd tip hRadius]
    have hP : ¬ 2*Real.pi/3<ζ.arg := by linarith only [Real.pi_pos,ha.2]
    have hN : ¬ ζ.arg< -(2*Real.pi/3) := by linarith only [Real.pi_pos,ha.1]
    simp only [endpointTwoLipAngularRegion,if_neg hP,if_neg hN]
  have hCut := (lensCutoff_bounds ρ C₁ ‖ζ‖ hd).1
  have hBlend := (lensBlend_bounds ρ c₁ C₁ ‖ζ‖ (lensCutoff ρ C₁ ‖ζ‖)
    hρ hc hC hSmall (lt_of_not_ge hRadius).le hCut.1 hCut.2).2.2
  have hα : Real.pi/2 ≤ lensTurnAngleAtSq ρ c₁ C₁ (‖ζ‖^2) := by
    unfold lensTurnAngleAtSq lensAlpha
    rw [Real.sqrt_sq (norm_nonneg ζ)]
    linarith only [hBlend,Real.pi_pos]
  have hP : ¬ lensTurnAngleAtSq ρ c₁ C₁ (‖ζ‖^2)<ζ.arg := not_lt_of_ge (ha.2.trans hα)
  have hN : ¬ ζ.arg< -(lensTurnAngleAtSq ρ c₁ C₁ (‖ζ‖^2)) :=
    not_lt_of_ge ((neg_le_neg hα).trans ha.1)
  simp only [endpointTwoLipAngularRegion,if_neg hP,if_neg hN]

end Nuttall.DeficitI
