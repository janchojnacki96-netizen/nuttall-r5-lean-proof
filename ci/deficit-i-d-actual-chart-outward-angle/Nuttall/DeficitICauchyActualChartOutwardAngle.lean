import Nuttall.DeficitILensCommonCollar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! Quantitative signed angle of the true exterior vertical within its
actual endpoint chart. The uniform inward-axis projection is the
already-proved physical center datum. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar

set_option autoImplicit false

theorem LensCommonCollar.Chart.forward_center_re_le_of_inward_margin
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ μ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ) (hμ : 0<μ)
    (hAxis : μ*‖Z₁ 0‖≤(-Z₁ 0).re) :
    μ/Q.V≤ -(F₁ A).re := by
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hz : (0:ℂ)∈ball (0:ℂ) Q.S := mem_ball_self hS
  have hV : ‖Z₁ 0‖≤Q.V := C.inverse_speed hz
  have hn : 0<‖Z₁ 0‖ := by linarith only [C.verticalTarget,Q.my_pos]
  have hInv : F₁ A=(Z₁ 0)⁻¹ := by
    have hh := (C.inverse 0 (ball_subset_closedBall hz)).2
    rw [C.zero] at hh
    rw [hh,inv_inv]
  refine (div_le_div_of_nonneg_left hμ.le hn hV).trans ?_
  rw [hInv,Complex.inv_re,←neg_div,←Complex.sq_norm]
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  calc
    μ/‖Z₁ 0‖*‖Z₁ 0‖^2=μ*‖Z₁ 0‖ := by field_simp [hn.ne'] <;> ring
    _≤ -(Z₁ 0).re := by simpa only [Complex.neg_re] using hAxis

set_option backward.isDefEq.respectTransparency false in
/-- The signed angular gate is valid throughout the doubled disk in
the same chart on the true affine vertical. -/
theorem LensCommonCollar.Chart.outward_vertical_signed_im_negative
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ μ ρ t : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ) (hμ : 0<μ)
    (hAxis : μ*‖Z₁ 0‖≤(-Z₁ 0).re)
    (hR : 2*ρ≤Q.R) (hSmall : Q.K*(2*ρ)<μ/Q.V)
    (ht : t∈Ioo 0 (2*ρ)) :
    σ*(F (A+((σ*t:ℝ):ℂ)*I)).im<0 := by
  let B := closedBall A (2*ρ)
  let w := A+((σ*t:ℝ):ℂ)*I
  have hB : ∀ z∈B, z∈closedBall A Q.R := fun _ hz => closedBall_subset_closedBall hR hz
  have hDist : ‖w-A‖=t := by
    change ‖A+((σ*t:ℝ):ℂ)*I-A‖=t
    rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    rcases C.sign with h|h <;> simp [h,abs_of_pos ht.1]
  have hw : w∈B := by rw [show B=closedBall A (2*ρ) from rfl,mem_closedBall,dist_eq_norm,hDist]; exact ht.2.le
  have hA : A∈B := mem_closedBall_self (ht.1.le.trans ht.2.le)
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hFA : F A=0 := by simpa only [C.zero] using C.right 0 (mem_closedBall_self hS.le)
  have hConv : Convex ℝ B := convex_closedBall _ _
  have hLipschitz (z : ℂ) (hz : z∈B) : ‖F₁ z-F₁ A‖≤Q.K*‖z-A‖ :=
    hConv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (C.forward x (hB x hx)).2.2.1.hasDerivWithinAt)
      (fun x hx => (C.forward x (hB x hx)).2.2.2) hA hz
  let G (z : ℂ) := F z-F₁ A*(z-A)
  have hGDeriv (z : ℂ) (hz : z∈B) : HasDerivAt G (F₁ z-F₁ A) z := by
    have hL : HasDerivAt (fun x : ℂ => F₁ A*(x-A)) (F₁ A) z := by
      simpa only [mul_one] using (((hasDerivAt_id' z).sub_const A).const_mul (F₁ A))
    change HasDerivAt (F - fun x : ℂ => F₁ A*(x-A)) (F₁ z-F₁ A) z
    exact (C.forward z (hB z hz)).1.sub hL
  have hGNorm (z : ℂ) (hz : z∈B) : ‖F₁ z-F₁ A‖≤Q.K*(2*ρ) :=
    (hLipschitz z hz).trans (mul_le_mul_of_nonneg_left
      (show ‖z-A‖≤2*ρ from by simpa only [B,mem_closedBall,dist_eq_norm] using hz)
      Q.K_nonneg)
  have hError' : ‖G w-G A‖≤(Q.K*(2*ρ))*‖w-A‖ :=
    hConv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hGDeriv z hz).hasDerivWithinAt) hGNorm hA hw
  have hError : ‖G w‖≤(Q.K*(2*ρ))*t := by
    rw [hDist,show G A=0 by simp [G,hFA],sub_zero] at hError'
    exact hError'
  have hProj : σ*(G w).im≤‖G w‖ := by
    have hh := abs_le.mp (Complex.abs_im_le_norm (G w))
    rcases C.sign with h|h
    · simpa only [h,one_mul] using hh.2
    · rw [h,neg_one_mul]; linarith only [hh.1]
  have hLine : σ*(F₁ A*(w-A)).im=t*(F₁ A).re := by
    rw [show w-A=((σ*t:ℝ):ℂ)*I by simp [w]]
    rcases C.sign with h|h <;>
      simp [h,Complex.mul_im,Complex.mul_re] <;> ring
  have hSplit : F w=G w+F₁ A*(w-A) := by dsimp only [G]; ring
  have hCen := C.forward_center_re_le_of_inward_margin hμ hAxis
  have hSlope : (F₁ A).re+Q.K*(2*ρ)<0 := by linarith only [hSmall,hCen]
  change σ*(F w).im<0
  calc
    σ*(F w).im=σ*(G w).im+t*(F₁ A).re := by
      rw [hSplit,Complex.add_im,mul_add,hLine]
    _≤(Q.K*(2*ρ))*t+t*(F₁ A).re := add_le_add_right (hProj.trans hError) _
    _<0 := by
      rw [show (Q.K*(2*ρ))*t+t*(F₁ A).re=t*((F₁ A).re+Q.K*(2*ρ)) by ring]
      exact mul_neg_of_pos_of_neg ht.1 hSlope

/-- Upper actual exit angle, directly in the same-radius physical
wedge's affine reference coordinates. -/
theorem LensCommonCollar.Chart.upper_outward_vertical_arg_negative
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {μ ρ t : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ 1) (hμ : 0<μ)
    (hAxis : μ*‖Z₁ 0‖≤(-Z₁ 0).re)
    (hR : 2*ρ≤Q.R) (hSmall : Q.K*(2*ρ)<μ/Q.V)
    (ht : t∈Ioo 0 (2*ρ)) :
    (F (A+t•I)).arg<0 := by
  apply Complex.arg_neg_iff.mpr
  simpa only [one_mul,Complex.real_smul] using
    C.outward_vertical_signed_im_negative hμ hAxis hR hSmall ht

end Nuttall.DeficitI
