import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

/-- Error of a radix-two butterfly before the final choice of discretization.
The factor M bounds the exact input on the twiddled branch. -/
theorem fourierButterfly_add_error {x y xh yh w wh z : ℂ} {E η M δ : ℝ}
    (hx : ‖xh-x‖ ≤ E) (hy : ‖yh-y‖ ≤ E) (hM : ‖y‖ ≤ M)
    (hw : ‖w‖ ≤ 1) (hη : ‖wh-w‖ ≤ η)
    (hz : ‖z-(xh+wh*yh)‖ ≤ δ) :
    ‖z-(x+w*y)‖ ≤ (2+η)*E+η*M+δ := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hy
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hη
  have hw' : ‖wh‖ ≤ 1+η := by
    calc
      ‖wh‖ = ‖w+(wh-w)‖ := by congr 1; ring
      _ ≤ ‖w‖+‖wh-w‖ := norm_add_le _ _
      _ ≤ 1+η := add_le_add hw hη
  have h₁ : ‖wh*(yh-y)‖ ≤ (1+η)*E := by
    rw [norm_mul]
    exact mul_le_mul hw' hy (norm_nonneg _) (add_nonneg zero_le_one hη₀)
  have h₂ : ‖(wh-w)*y‖ ≤ η*M := by
    rw [norm_mul]
    exact mul_le_mul hη hM (norm_nonneg _) hη₀
  calc
    ‖z-(x+w*y)‖ =
        ‖(z-(xh+wh*yh))+((xh-x)+(wh*(yh-y)+(wh-w)*y))‖ := by congr 1; ring
    _ ≤ ‖z-(xh+wh*yh)‖ + (‖xh-x‖+(‖wh*(yh-y)‖+‖(wh-w)*y‖)) :=
      (norm_add_le _ _).trans (add_le_add_right
        ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
    _ ≤ δ+(E+((1+η)*E+η*M)) := add_le_add hz (add_le_add hx (add_le_add h₁ h₂))
    _ = _ := by ring

theorem fourierButterfly_sub_error {x y xh yh w wh z : ℂ} {E η M δ : ℝ}
    (hx : ‖xh-x‖ ≤ E) (hy : ‖yh-y‖ ≤ E) (hM : ‖y‖ ≤ M)
    (hw : ‖w‖ ≤ 1) (hη : ‖wh-w‖ ≤ η)
    (hz : ‖z-(xh-wh*yh)‖ ≤ δ) :
    ‖z-(x-w*y)‖ ≤ (2+η)*E+η*M+δ := by
  have hy' : ‖-yh - -y‖ ≤ E := by
    rw [show -yh - -y = -(yh-y) by ring, norm_neg]
    exact hy
  have hz' : ‖z-(xh+wh*(-yh))‖ ≤ δ := by simpa [sub_eq_add_neg] using hz
  simpa [sub_eq_add_neg] using fourierButterfly_add_error (y:= -y) (yh:= -yh)
    hx hy' (by simpa using hM) hw hη hz'

#print axioms fourierButterfly_add_error
#print axioms fourierButterfly_sub_error

end Nuttall
