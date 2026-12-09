import Nuttall.LimitTwoMellinScaledContour
import Nuttall.LimitTwoMellinLocalGaussian
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Isolate the upper vertical saddle segment and the three genuinely
different error sources on the exact scaled contour. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory Filter Metric
open scoped Interval ComplexConjugate Topology

private theorem scaled_upper_ray_integrableOn {S : Finset ℕ} {q a : ℕ}
    {t Z b : ℝ} (ha : 0<a) (hZ : 0<Z) (hb : 0<b) :
    IntegrableOn (fun y : ℝ => frozenMellinIntegrand S q a t Z ((a:ℂ)*((y:ℂ)*Complex.I))) (Ioi b) := by
  let f := frozenMellinIntegrand S q a t Z
  let g := fun y : ℝ => f ((y:ℂ)*Complex.I)
  let A := (a:ℝ)
  have haR : 0<A := by unfold A; exact_mod_cast ha
  have hAb : 0<A*b := mul_pos haR hb
  have hUp : IntegrableOn g (Ioi (A*b)) := by
    have H := frozenMellin_integrableOn_vertical_of_dist_zero (S:=S) (q:=q) (a:=a) (t:=t)
      hZ (show (0:ℝ)≤0 by norm_num) hAb measurableSet_Ioi (s:=Ioi (A*b)) (fun y hy => by
        have H : A*b≤|y| := (le_of_lt (show A*b<y from hy)).trans (le_abs_self y)
        simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using H)
    simpa using H
  have hDer (y : ℝ) (_ : y∈Ioi b) : HasDerivWithinAt (fun v : ℝ => A*v) A (Ioi b) y := by
    convert ((hasDerivAt_id y).const_mul A).hasDerivWithinAt using 1 <;> simp
  have hInj : InjOn (fun y : ℝ => A*y) (Ioi b) :=
    fun x _ y _ h => mul_left_cancel₀ haR.ne' h
  have HI : (fun y : ℝ => A*y) '' Ioi b = Ioi (A*b) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mul_lt_mul_of_pos_left hx haR
    · intro hy
      refine ⟨y/A,?_,mul_div_cancel₀ _ haR.ne'⟩
      exact (lt_div_iff₀ haR).mpr (by simpa [mul_comm] using hy)
  have H := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hDer hInj g).mp
    (show IntegrableOn g ((fun y : ℝ => A*y) '' Ioi b) from by rwa [HI])
  have H' := H.smul (c:=A⁻¹)
  have E (y : ℝ) : ((A*y:ℝ):ℂ)*Complex.I=(a:ℂ)*((y:ℂ)*Complex.I) := by unfold A; push_cast; ring
  change Integrable (A⁻¹ • fun y : ℝ => |A| • f (((A*y:ℝ):ℂ)*Complex.I)) _ at H'
  simpa only [Pi.smul_def,abs_of_pos haR,smul_smul,inv_mul_cancel₀ haR.ne',one_smul,E,IntegrableOn,f] using H'


noncomputable def mellinSaddleVerticalSegment (F : ℂ → ℂ) (w : ℂ) (δ : ℝ) : ℂ :=
  ∫ y : ℝ in -δ..δ, F (w+(y:ℂ)*Complex.I)

theorem mellinSaddleVerticalSegment_eq (F : ℂ → ℂ) (w : ℂ) (δ : ℝ) :
    mellinSaddleVerticalSegment F w δ =
      mellinVertical F w.re (w.im-δ) (w.im+δ) := by
  unfold mellinSaddleVerticalSegment mellinVertical
  have H := intervalIntegral.integral_comp_add_right
    (a:= -δ) (b:=δ) (fun y : ℝ => F ((w.re:ℂ)+(y:ℂ)*Complex.I)) w.im
  rw [show -δ+w.im=w.im-δ by ring,add_comm δ w.im] at H
  rw [← H]
  apply intervalIntegral.integral_congr
  intro y _
  congr 1
  have E : (w.re:ℂ)+(w.im:ℂ)*Complex.I=w := Complex.re_add_im w
  push_cast
  rw [add_mul,add_left_comm,E,add_comm]

/-- At the same moving endpoints, displace only the bounded central
piece of the upper ray. No pole lies in the rectangle. -/
theorem scaled_upper_ray_eq_saddle_and_errors {S : Finset ℕ} {q a : ℕ}
    {t Z b δ : ℝ} {w : ℂ} (ha : 0<a) (hZ : 0<Z) (hb : 0<b)
    (hδ : 0<δ) (hbw : b≤w.im-δ) :
    let F := fun z => frozenMellinIntegrand S q a t Z ((a:ℂ)*z)
    let V := Ioi b \ Ioc (w.im-δ) (w.im+δ)
    (∫ y in Ioi b, F ((y:ℂ)*Complex.I)) =
      mellinSaddleVerticalSegment F w δ+
      ((∫ y in V, F ((y:ℂ)*Complex.I))+
        Complex.I⁻¹*(mellinHorizontal F 0 w.re (w.im-δ)-mellinHorizontal F 0 w.re (w.im+δ))) := by
  intro F V
  let f := frozenMellinIntegrand S q a t Z
  let A := (a:ℝ)
  have haR : 0<A := by unfold A; exact_mod_cast ha
  have hlo : 0<A*(w.im-δ) := mul_pos haR (hb.trans_le hbw)
  have hδ' : w.im-δ≤w.im+δ := by linarith only [hδ]
  have h₀ : (0:ℝ)∉uIcc (A*(w.im-δ)) (A*(w.im+δ)) := by
    rw [uIcc_of_le (mul_le_mul_of_nonneg_left hδ' haR.le)]
    exact fun H => (not_le_of_gt hlo) H.1
  have HC := frozenMellin_rectangle_eq_zero_off_real (S:=S) (q:=q) (a:=a) (t:=t) hZ
    (u:=A*0) (v:=A*w.re) h₀
  change mellinHorizontal f (A*0) (A*w.re) (A*(w.im-δ)) -
    mellinHorizontal f (A*0) (A*w.re) (A*(w.im+δ)) +
    Complex.I • mellinVertical f (A*w.re) (A*(w.im-δ)) (A*(w.im+δ)) -
    Complex.I • mellinVertical f (A*0) (A*(w.im-δ)) (A*(w.im+δ)) = 0 at HC
  rw [← mellinHorizontal_scale,← mellinHorizontal_scale,← mellinVertical_scale,← mellinVertical_scale] at HC
  simp only [smul_eq_mul,Complex.real_smul,Complex.ofReal_natCast] at HC
  have HC' : mellinHorizontal F 0 w.re (w.im-δ)-mellinHorizontal F 0 w.re (w.im+δ)+
    Complex.I*mellinVertical F w.re (w.im-δ) (w.im+δ)-
    Complex.I*mellinVertical F 0 (w.im-δ) (w.im+δ) = 0 := by
    have E : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    refine (mul_eq_zero.mp ?_).resolve_left E
    linear_combination HC
  have HSub : Ioc (w.im-δ) (w.im+δ) ⊆ Ioi b := fun y hy => hbw.trans_lt hy.1
  have HH := setIntegral_sdiff measurableSet_Ioc (scaled_upper_ray_integrableOn (S:=S) (q:=q) (t:=t) ha hZ hb) HSub
  change (∫ y in V, F ((y:ℂ)*Complex.I)) =
    (∫ y in Ioi b, F ((y:ℂ)*Complex.I)) -
      (∫ y in Ioc (w.im-δ) (w.im+δ), F ((y:ℂ)*Complex.I)) at HH
  rw [← intervalIntegral.integral_of_le hδ'] at HH
  have HVert : (∫ y : ℝ in w.im-δ..w.im+δ, F ((y:ℂ)*Complex.I)) =
     mellinVertical F 0 (w.im-δ) (w.im+δ) := by simp [mellinVertical]
  rw [HVert] at HH
  rw [mellinSaddleVerticalSegment_eq]
  apply mul_left_cancel₀ Complex.I_ne_zero
  simp only [mul_add,← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero,one_mul]
  linear_combination -Complex.I*HH-HC'

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.scaled_upper_ray_eq_saddle_and_errors
