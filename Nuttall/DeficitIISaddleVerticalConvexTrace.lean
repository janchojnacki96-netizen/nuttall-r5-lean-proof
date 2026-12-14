import Nuttall.DeficitIISaddleLiteralVerticalPhysicalRadius

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

/-- A convex physical trace for the vertical move, on the same side of both
lines. Positivity is required only at the two real trace endpoints. -/
theorem d81_vertical_convex_trace
    (a b : ℝ) (c : ℂ) (s : ℝ)
    (hRight : a < (cartPoint a b + I*c).re)
    (hAbove : b < (cartPoint a b + I*c).im)
    (hEnd : b < (cartPoint a b + I*(c+(s:ℂ))).im) :
    ∃ K : Set ℂ, Convex ℝ K ∧ c∈K ∧ c+(s:ℂ)∈K ∧
      ∀ v∈K, a < (cartPoint a b + I*v).re ∧
        b < (cartPoint a b + I*v).im := by
  let K : Set ℂ := {v | v.im=c.im ∧ 0 < v.re}
  have hL (v : ℂ) : (cartPoint a b+I*v).re = a-v.im := by
    simp [Complex.add_re, Complex.mul_re, cartPoint_re, sub_eq_add_neg]
  have hU (v : ℂ) : (cartPoint a b+I*v).im = b+v.re := by
    simp [Complex.add_im, Complex.mul_im, cartPoint_im]
  have hR : c.im < 0 := by
    rw [hL] at hRight
    linarith
  have hc : 0 < c.re := by rw [hU] at hAbove; linarith
  have he : 0 < (c+(s:ℂ)).re := by rw [hU] at hEnd; linarith
  refine ⟨K, ?_, ⟨rfl,hc⟩, ⟨by simp,he⟩, ?_⟩
  · intro x hx y hy k l hk hl hkl
    change x.im=c.im ∧ 0<x.re at hx
    change y.im=c.im ∧ 0<y.re at hy
    change (k • x+l • y).im=c.im ∧ 0<(k • x+l • y).re
    have hre (m : ℝ) (v : ℂ) : (m • v).re=m*v.re := by
      rw [Complex.real_smul, Complex.mul_re]
      simp
    have him (m : ℝ) (v : ℂ) : (m • v).im=m*v.im := by
      rw [Complex.real_smul, Complex.mul_im]
      simp
    rw [Complex.add_re, Complex.add_im, hre, hre, him, him, hx.1, hy.1]
    constructor
    · rw [← add_mul, hkl, one_mul]
    · rcases hk.eq_or_lt with hk₀ | hk₁
      · have hl₁ : 0<l := by linarith
        simpa only [← hk₀, zero_mul, zero_add] using mul_pos hl₁ hy.2
      · exact add_pos_of_pos_of_nonneg (mul_pos hk₁ hx.2) (mul_nonneg hl hy.2.le)
  · intro v hv
    change v.im=c.im ∧ 0<v.re at hv
    rw [hL,hU,hv.1]
    constructor <;> linarith only [hR,hv.2]

end
end Nuttall.DeficitII
