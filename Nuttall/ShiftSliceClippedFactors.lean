import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall

/-- A clipped real distance controls the normalized modulus of a
complex polynomial root factor on the central interval. -/
theorem clippedDistance_mul_rootScale_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/3)
    (z : ℂ) :
    (min |u-z.re| (1/3:ℝ)/2)*(1+‖z‖) ≤ ‖(u:ℂ)-z‖ := by
  let d := min |u-z.re| (1/3:ℝ)
  let w := ‖(u:ℂ)-z‖
  have hd : 0 ≤ d := le_min (abs_nonneg _) (by norm_num)
  have hd' : d ≤ (1/3:ℝ) := min_le_right _ _
  have hdw : d ≤ w := (min_le_left _ _).trans
    (by simpa [w, Complex.sub_re] using Complex.abs_re_le_norm ((u:ℂ)-z))
  have hz : ‖z‖ ≤ w+u := by
    have he : (z-(u:ℂ))+(u:ℂ) = z := sub_add_cancel _ _
    simpa only [w,he,norm_sub_rev z (u:ℂ),Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hu] using norm_add_le (z-(u:ℂ)) (u:ℂ)
  have hw : 0 ≤ w := norm_nonneg _
  have h := mul_le_mul_of_nonneg_left hz hd
  have hdu := mul_le_mul_of_nonneg_left hu' hd
  have hdw' := mul_le_mul_of_nonneg_right hd' hw
  change (d/2)*(1+‖z‖) ≤ w
  nlinarith only [h,hdu,hdw',hdw,hw]

/-- The normalized Vandermonde factor dominates the clipped distance
for every nonnegative value of the other node. -/
theorem clippedDistance_mul_vandermondeScale_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min |u-v| (1/3:ℝ)*(1+Real.exp (4*v)) ≤
      |Real.exp (4*u)-Real.exp (4*v)| := by
  let d := min |u-v| (1/3:ℝ)
  have hd : 0 ≤ d := le_min (abs_nonneg _) (by norm_num)
  have hd₃ : d ≤ (1/3:ℝ) := min_le_right _ _
  change d*(1+Real.exp (4*v)) ≤ _
  rcases le_total u v with h | h
  · let A := Real.exp (4*u)
    let E := Real.exp (4*(v-u))
    have hA : 1 ≤ A := Real.one_le_exp (by linarith)
    have hA₀ : 0 ≤ A := by linarith
    have he : 1+4*(v-u) ≤ E := by simpa only [add_comm] using Real.add_one_le_exp (4*(v-u))
    have hde : d ≤ v-u := by
      dsimp [d]
      rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact min_le_left _ _
    have hE : 1 ≤ E := by linarith
    have hmain : 1+d ≤ (1-d)*E := by
      have ha := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-d by linarith)
      have hb := mul_le_mul_of_nonneg_right hd₃ (sub_nonneg.mpr h)
      nlinarith only [ha,hb,hde]
    have hvu : Real.exp (4*v) = A*E := by
      dsimp [A,E]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hvu, abs_of_nonpos (show A-A*E ≤ 0 by nlinarith only [mul_le_mul_of_nonneg_left hE hA₀])]
    have h₁ := mul_le_mul_of_nonneg_left hmain hA₀
    have h₂ := mul_le_mul_of_nonneg_left hA hd
    nlinarith only [h₁,h₂]
  · let A := Real.exp (4*v)
    let E := Real.exp (4*(u-v))
    have hA : 1 ≤ A := Real.one_le_exp (by linarith)
    have hA₀ : 0 ≤ A := by linarith
    have he : 1+4*(u-v) ≤ E := by simpa only [add_comm] using Real.add_one_le_exp (4*(u-v))
    have hde : d ≤ u-v := by
      dsimp [d]
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact min_le_left _ _
    have hE : 1 ≤ E := by linarith
    have hvu : Real.exp (4*u) = A*E := by
      dsimp [A,E]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hvu, abs_of_nonneg (show 0 ≤ A*E-A by nlinarith only [mul_le_mul_of_nonneg_left hE hA₀])]
    have he' : 2*d ≤ E-1 := by linarith
    have h₁ := mul_le_mul_of_nonneg_left he' hA₀
    have h₂ := mul_le_mul_of_nonneg_left hA hd
    nlinarith only [h₁,h₂]

#print axioms clippedDistance_mul_rootScale_le
#print axioms clippedDistance_mul_vandermondeScale_le

end Nuttall
