import Nuttall.FourierExactGridPhase
import Nuttall.FourierRoundedProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Nuttall

/-- Componentwise trig enclosures and an argument enclosure suffice
to bound the error of each proposed fixed-point FFT root. -/
theorem witness_root_error_of_component_enclosures
    {N : ℕ} (d : ℤ) (g : FourierGridPair) {θ a b e : ℝ}
    (hθ : |θ-2*Real.pi/(N:ℝ)| ≤ e)
    (hc : |(g.re:ℝ)/(d:ℝ)-Real.cos θ| ≤ a)
    (hs : |(g.im:ℝ)/(d:ℝ)-Real.sin θ| ≤ b) :
    ‖g.decode d-witnessDFTRoot N‖ ≤ a+b+2*e := by
  let ψ := 2*Real.pi/(N:ℝ)
  have he : witnessDFTRoot N = Complex.exp ((ψ:ℂ)*Complex.I) := by
    unfold witnessDFTRoot
    dsimp [ψ]
    push_cast
    congr 1
    ring
  have hre : (witnessDFTRoot N).re = Real.cos ψ := by
    rw [he,Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re,Complex.sin_ofReal_im,Complex.mul_re]
  have him : (witnessDFTRoot N).im = Real.sin ψ := by
    rw [he,Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im,Complex.sin_ofReal_re,Complex.mul_im]
  have hC : |(g.decode d-witnessDFTRoot N).re| ≤ a+e := by
    rw [Complex.sub_re,hre]
    change |(g.re:ℝ)/(d:ℝ)-Real.cos ψ| ≤ a+e
    calc
      _ = |((g.re:ℝ)/(d:ℝ)-Real.cos θ)+(Real.cos θ-Real.cos ψ)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hc ((Real.abs_cos_sub_cos_le θ ψ).trans hθ))
  have hS : |(g.decode d-witnessDFTRoot N).im| ≤ b+e := by
    rw [Complex.sub_im,him]
    change |(g.im:ℝ)/(d:ℝ)-Real.sin ψ| ≤ b+e
    calc
      _ = |((g.im:ℝ)/(d:ℝ)-Real.sin θ)+(Real.sin θ-Real.sin ψ)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hs ((Real.abs_sin_sub_sin_le θ ψ).trans hθ))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hC hS).trans_eq (by ring))

/-- The factor 2/π is stable under the approximation of π used for
the native proposed transform, independently of its integer rounding. -/
theorem witness_double_reciprocal_error {x y e : ℝ} (hx : 3 ≤ x) (hy : 3 ≤ y)
    (he : 0 ≤ e) (h : |x-y| ≤ e) :
    |2/x-2/y| ≤ (2/9)*e := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hxy : 9 ≤ x*y := by
    have H := mul_le_mul hx hy (by norm_num : (0:ℝ) ≤ 3) hx'.le
    linarith only [H]
  rw [show (2:ℝ)/x-2/y = 2*(y-x)/(x*y) by
    field_simp [hx'.ne',hy'.ne'] <;> ring,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_sub_comm y x,abs_of_pos (mul_pos hx' hy')]
  calc
    _ ≤ 2*e/(x*y) := div_le_div_of_nonneg_right (by gcongr) (mul_nonneg hx'.le hy'.le)
    _ ≤ 2*e/9 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hxy
    _ = _ := by ring

#print axioms witness_root_error_of_component_enclosures
#print axioms witness_double_reciprocal_error

end Nuttall
