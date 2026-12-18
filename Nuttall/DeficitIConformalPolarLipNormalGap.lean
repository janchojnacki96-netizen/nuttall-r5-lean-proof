import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Conformal endpoint-lip side test. After rotation to put
the base model point on the positive real axis, compare its
varying argument with the exact lip angle at its varying
radius. This does not require increasing physical Im. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Relative-angle signed test, in a chart rotated by the
basepoint angle. The angle profile is expressed as a function
of squared model radius, so no branch of Arg is differentiated. -/
def rotatedPolarLipGap (Θ : ℝ→ℝ) (r : ℝ) (w : ℂ) : ℝ :=
  let δ := Θ (‖w‖^2)-Θ (r^2)
  w.im*Real.cos δ-w.re*Real.sin δ

/-- Exact derivative of the polar lip test at the rotated
model point r. The second term is the contribution from
the variation of the model radius. -/
theorem rotatedPolarLipGap_hasDerivAt
    {Z : ℝ→ℂ} {v : ℂ} {Θ : ℝ→ℝ} {r β : ℝ}
    (hZ : HasDerivAt Z v 0) (h0 : Z 0=(r:ℂ)) (hr : 0<r)
    (hΘ : HasDerivAt Θ β (r^2)) :
    HasDerivAt (fun t : ℝ => rotatedPolarLipGap Θ r (Z t))
      (v.im-2*r^2*β*v.re) 0 := by
  have hRe : HasDerivAt (fun t : ℝ => (Z t).re) v.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hZ
  have hIm : HasDerivAt (fun t : ℝ => (Z t).im) v.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hZ
  have hr0 : (Z 0).re=r := by rw [h0,Complex.ofReal_re]
  have hi0 : (Z 0).im=0 := by rw [h0,Complex.ofReal_im]
  let n (t : ℝ) := ‖Z t‖^2
  have hn0 : n 0=r^2 := by simp [n,h0,Complex.norm_of_nonneg hr.le]
  have hn : HasDerivAt n (2*r*v.re) 0 := by
    have H := (hRe.pow 2).add (hIm.pow 2)
    have hFn : n=(fun t : ℝ => (Z t).re^2+(Z t).im^2) := by
      funext t
      change ‖Z t‖^2=(Z t).re^2+(Z t).im^2
      have H := Complex.sq_norm (Z t)
      simpa only [Complex.normSq_apply,pow_two] using H
    rw [hFn]
    convert H using 1 <;> simp only [hr0,hi0] <;> ring
  let θ (t : ℝ) := Θ (n t)-Θ (r^2)
  have hΘ' : HasDerivAt Θ β (n 0) := by rwa [hn0]
  have hθ : HasDerivAt θ (β*(2*r*v.re)) 0 :=
    (hΘ'.comp 0 hn).sub_const (Θ (r^2))
  have hθ0 : θ 0=0 := by simp only [θ,hn0,sub_self]
  have H := (hIm.mul hθ.cos).sub (hRe.mul hθ.sin)
  change HasDerivAt (fun t : ℝ => rotatedPolarLipGap Θ r (Z t)) _ 0 at H
  convert H using 1 <;> simp only [hr0,hi0,hθ0,Real.sin_zero,Real.cos_zero] <;> ring

/-- For the conformally rotated image of an oriented normal,
the exact slope is signed radial speed times a positive square
correction. This covers genuine turning lips even at a
horizontal physical tangent. -/
theorem rotatedPolarLipGap_of_oriented_radial_tangent
    {Z : ℝ→ℂ} {Θ : ℝ→ℝ} {r β speed σ : ℝ}
    (hZ : HasDerivAt Z (((σ*speed:ℝ):ℂ)*(Complex.I-((2*r^2*β:ℝ):ℂ))) 0)
    (h0 : Z 0=(r:ℂ)) (hr : 0<r) (hΘ : HasDerivAt Θ β (r^2)) :
    HasDerivAt (fun t : ℝ => rotatedPolarLipGap Θ r (Z t))
      (σ*speed*(1+(2*r^2*β)^2)) 0 := by
  have H := rotatedPolarLipGap_hasDerivAt hZ h0 hr hΘ
  have hre : ((r:ℂ)^2).re=r^2 := by rw [← Complex.ofReal_pow,Complex.ofReal_re]
  have him : ((r:ℂ)^2).im=0 := by rw [← Complex.ofReal_pow,Complex.ofReal_im]
  convert H using 1 <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,hre,him] <;> ring

/-- Exact strict sign of the local polar face test along the
actual signed radial-normal direction, with h approaching
zero on the positive half-line. -/
theorem rotatedPolarLipGap_eventually_oriented_sign
    {Z : ℝ→ℂ} {Θ : ℝ→ℝ} {r β speed σ : ℝ}
    (hZ : HasDerivAt Z (((σ*speed:ℝ):ℂ)*(Complex.I-((2*r^2*β:ℝ):ℂ))) 0)
    (h0 : Z 0=(r:ℂ)) (hr : 0<r) (hΘ : HasDerivAt Θ β (r^2)) (hsp : 0<speed) :
    (σ=1 → ∀ᶠ t in 𝓝[>] (0:ℝ), 0<rotatedPolarLipGap Θ r (Z t)) ∧
      (σ= -1 → ∀ᶠ t in 𝓝[>] (0:ℝ), rotatedPolarLipGap Θ r (Z t)<0) := by
  let g := fun t : ℝ => rotatedPolarLipGap Θ r (Z t)
  have hg0 : g 0=0 := by simp [g,rotatedPolarLipGap,h0,Complex.norm_of_nonneg hr.le]
  have hD : HasDerivAt g (σ*speed*(1+(2*r^2*β)^2)) 0 :=
    rotatedPolarLipGap_of_oriented_radial_tangent hZ h0 hr hΘ
  have hP : 0<speed*(1+(2*r^2*β)^2) := mul_pos hsp (by positivity)
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  constructor
  · intro hσ
    have hp : 0<σ*speed*(1+(2*r^2*β)^2) := by rwa [hσ,one_mul]
    filter_upwards [hPos,hD.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hp)] with t ht hq
    change 0<t⁻¹ • (g (0+t)-g 0) at hq
    rw [zero_add,hg0,sub_zero,smul_eq_mul] at hq
    have H := mul_lt_mul_of_pos_left hq ht
    rwa [mul_zero,←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at H
  · intro hσ
    have hp : σ*speed*(1+(2*r^2*β)^2)<0 := by rw [hσ]; nlinarith only [hP]
    filter_upwards [hPos,hD.tendsto_slope_zero_right.eventually (Iio_mem_nhds hp)] with t ht hq
    change t⁻¹ • (g (0+t)-g 0)<0 at hq
    rw [zero_add,hg0,sub_zero,smul_eq_mul] at hq
    have H := mul_lt_mul_of_pos_left hq ht
    rwa [mul_zero,←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at H

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.rotatedPolarLipGap_hasDerivAt
#print axioms Nuttall.DeficitI.rotatedPolarLipGap_of_oriented_radial_tangent
#print axioms Nuttall.DeficitI.rotatedPolarLipGap_eventually_oriented_sign
