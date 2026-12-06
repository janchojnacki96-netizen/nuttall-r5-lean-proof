import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Norm

namespace Nuttall

open scoped BigOperators

/-- User-selected Taylor order, used as the analytic specification for
a high-precision interval evaluator. No fixed 65-term cap is assumed. -/
noncomputable def witnessExpPartial (z : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, z^k/(k.factorial:ℂ)

theorem norm_witnessExpPartial_error {z : ℂ} (hz : ‖z‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.exp z-witnessExpPartial z n‖ ≤ 2/(n.factorial:ℝ) := by
  have hnR : (2:ℝ) ≤ (n.succ:ℝ) := by exact_mod_cast (show 2≤n.succ by omega)
  have hdiv : ‖z‖/(n.succ:ℝ) ≤ 1/2 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    linarith only [hz,hnR]
  refine (Complex.exp_bound' (n:=n) hdiv).trans ?_
  have h := div_le_div_of_nonneg_right (pow_le_one₀ (n:=n) (norm_nonneg z) hz)
    (by positivity : 0≤(n.factorial:ℝ))
  linarith only [h,show (2:ℝ)/(n.factorial:ℝ)=(1/(n.factorial:ℝ))*2 by ring]

/-- Root real and imaginary parts share the same rational Taylor error
radius. For an FFT length at least eight its root angle has modulus
below one, so no additional complex range reduction is required. -/
theorem witness_trig_partial_bounds {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |Real.cos x-(witnessExpPartial ((x:ℂ)*Complex.I) n).re| ≤ 2/(n.factorial:ℝ) ∧
    |Real.sin x-(witnessExpPartial ((x:ℂ)*Complex.I) n).im| ≤ 2/(n.factorial:ℝ) := by
  let z := (x:ℂ)*Complex.I
  have hz : ‖z‖ ≤ 1 := by simpa [z,norm_mul,Complex.norm_real,Real.norm_eq_abs] using hx
  have H := norm_witnessExpPartial_error hz hn
  have hre : (Complex.exp z).re = Real.cos x := by
    dsimp [z]
    rw [Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
    simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  have him : (Complex.exp z).im = Real.sin x := by
    dsimp [z]
    rw [Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,zero_mul,add_zero,zero_add]
  constructor
  · rw [← hre,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans H
  · rw [← him,← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans H

/-- Pure real exponential projections are treated by the same Taylor
bound on the signed range-reduced argument. Positive powers are then
handled by exact grid-aware interval squaring. -/
theorem witness_realExp_partial_bound {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    |Real.exp x-(witnessExpPartial (x:ℂ) n).re| ≤ 2/(n.factorial:ℝ) := by
  have H := norm_witnessExpPartial_error (z:=(x:ℂ))
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx) hn
  have he : (Complex.exp (x:ℂ)).re = Real.exp x := by simp [← Complex.ofReal_exp]
  rw [← he,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans H

#print axioms norm_witnessExpPartial_error
#print axioms witness_trig_partial_bounds
#print axioms witness_realExp_partial_bound

end Nuttall
