import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Nuttall

open Set Complex MeasureTheory
open scoped Interval

/-- Write out the horizontal change of contour, retaining the two vertical
edges. The height may have either sign; the interval integrals carry the
orientation. -/
theorem fourier_rectangle_shift_eq (f : ℂ → ℂ) {a b h : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b ×ℂ uIcc 0 h))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo (min 0 h) (max 0 h))) :
    (∫ x in a..b, f (x:ℂ)) - (∫ x in a..b, f ((x:ℂ)+(h:ℂ)*I)) =
      I * (∫ y in (0:ℝ)..h, f ((a:ℂ)+(y:ℂ)*I)) -
      I * (∫ y in (0:ℝ)..h, f ((b:ℂ)+(y:ℂ)*I)) := by
  let z : ℂ := a
  let w : ℂ := (b:ℂ)+(h:ℂ)*I
  have zr : z.re = a := rfl
  have zi : z.im = 0 := rfl
  have wr : w.re = b := by simp [w,Complex.add_re,Complex.mul_re]
  have wi : w.im = h := by simp [w,Complex.add_im,Complex.mul_im]
  have H := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
    (by simpa only [zr,zi,wr,wi,uIcc_of_le hab] using hc)
    (by simpa only [zr,zi,wr,wi,min_eq_left hab,max_eq_right hab] using hd)
  simp only [zr,zi,wr,wi,Complex.ofReal_zero,zero_mul,add_zero,smul_eq_mul] at H
  exact sub_eq_zero.mp (by
    calc
      _ = (∫ x in a..b, f (x:ℂ)) - (∫ x in a..b, f ((x:ℂ)+(h:ℂ)*I)) +
        I * (∫ y in (0:ℝ)..h, f ((b:ℂ)+(y:ℂ)*I)) -
        I * (∫ y in (0:ℝ)..h, f ((a:ℂ)+(y:ℂ)*I)) := by abel
      _ = 0 := H)

/-- The finite horizontal integrals coincide when the vertical traces of
the Fourier-weighted integrand agree. -/
theorem fourier_rectangle_shift_of_periodic_edges (f : ℂ → ℂ) {a b h : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b ×ℂ uIcc 0 h))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo (min 0 h) (max 0 h)))
    (hp : ∀ y ∈ uIcc (0:ℝ) h, f ((a:ℂ)+(y:ℂ)*I) = f ((b:ℂ)+(y:ℂ)*I)) :
    (∫ x in a..b, f (x:ℂ)) = ∫ x in a..b, f ((x:ℂ)+(h:ℂ)*I) := by
  have H := fourier_rectangle_shift_eq f hab hc hd
  rw [intervalIntegral.integral_congr hp,sub_self] at H
  exact sub_eq_zero.mp H

/-- For a decaying integrand the two finite vertical traces give a direct
error bound on changing the horizontal contour. -/
theorem norm_fourier_rectangle_shift_sub_le
    (f : ℂ → ℂ) {a b h A B : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b ×ℂ uIcc 0 h))
    (hd : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo (min 0 h) (max 0 h)))
    (ha : ∀ y ∈ uIoc (0:ℝ) h, ‖f ((a:ℂ)+(y:ℂ)*I)‖ ≤ A)
    (hb : ∀ y ∈ uIoc (0:ℝ) h, ‖f ((b:ℂ)+(y:ℂ)*I)‖ ≤ B) :
    ‖(∫ x in a..b, f (x:ℂ)) - (∫ x in a..b, f ((x:ℂ)+(h:ℂ)*I))‖ ≤ (A+B)*|h| := by
  rw [fourier_rectangle_shift_eq f hab hc hd]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_I,one_mul]
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const ha
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero] at h₁ h₂
  rw [add_mul]
  exact add_le_add h₁ h₂

#print axioms fourier_rectangle_shift_of_periodic_edges
#print axioms norm_fourier_rectangle_shift_sub_le

end Nuttall
