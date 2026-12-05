import Nuttall.FourierPeriodizationSampleError
import Mathlib.Analysis.Complex.Norm

namespace Nuttall

/-- At the origin, the period is six. At the endpoint the central
term itself costs at most one exterior-envelope unit; it is not zero. -/
theorem witnessOrigin_real_sample_and_nyquist_error (f : ℝ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ u : ℝ, 3 ≤ |u| → ‖f u‖ ≤ C*Real.exp (-|u|)) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 3 →
      |(∑' n : ℤ, f (x+(n:ℝ)*6)).re-(f x).re| ≤ 4*C) ∧
      |(∑' n : ℤ, f (3+(n:ℝ)*6)).re| ≤ 5*C := by
  let g (x : ℝ) : ℂ := ∑' n : ℤ, f (x+(n:ℝ)*6)
  have hD : 1/2 ≤ 1-Real.exp (-6) := by
    have H := Real.add_one_le_exp (6:ℝ)
    rw [Real.exp_neg]
    have H' := inv_anti₀ (by norm_num : (0:ℝ)<2)
      (show 2≤Real.exp 6 by linarith)
    norm_num at H' ⊢
    linarith
  have he : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hb : 2*(C*Real.exp (-3))/(1-Real.exp (-6)) ≤ 4*C := by
    apply (div_le_iff₀ (by linarith only [hD])).mpr
    have A := mul_le_mul_of_nonneg_left he hC
    have B := mul_le_mul_of_nonneg_left hD (by positivity : 0≤4*C)
    nlinarith only [A,B]
  have hmain (x : ℝ) (hx : 0≤x) (hx' : x≤3) :
      |(g x).re-(f x).re| ≤ 4*C := by
    have H := norm_periodization_sub_center_le f (T:=6) (by norm_num) hx
      (by norm_num; exact hx') hC (by intro u hu; apply hf u; norm_num at hu ⊢; exact hu)
    have H' : ‖g x - f x‖ ≤ 4*C := H.trans (by norm_num at hb ⊢; exact hb)
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (g x-f x)).trans H'
  refine ⟨hmain, ?_⟩
  have hc : |(f 3).re| ≤ C := by
    have H : ‖f 3‖ ≤ C*Real.exp (-3) := by
      simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤3)] using hf 3 (by norm_num)
    exact (Complex.abs_re_le_norm _).trans (H.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC))
  change |(g 3).re| ≤ 5*C
  rw [show (g 3).re = ((g 3).re-(f 3).re)+(f 3).re by ring]
  exact (abs_add_le ..).trans ((add_le_add (hmain 3 (by norm_num) le_rfl) hc).trans_eq (by ring))

#print axioms witnessOrigin_real_sample_and_nyquist_error

end Nuttall
