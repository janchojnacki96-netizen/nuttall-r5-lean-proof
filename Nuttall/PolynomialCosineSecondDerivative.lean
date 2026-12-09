import Nuttall.PolynomialCosineLift
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

namespace Nuttall

open Polynomial Set Complex
open scoped Polynomial

/-- Entire extension estimate for a degree-n polynomial composed with cosine. -/
theorem norm_eval_complex_cos_le {P : ℂ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    {a b : ℂ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ t : ℝ, |t| ≤ 1 → ‖P.eval (a+b*(t:ℂ))‖ ≤ B) (z : ℂ) :
    ‖P.eval (a+b*Complex.cos z)‖ ≤ B*Real.exp ((n:ℝ)*|z.im|) := by
  let w := Complex.exp (z*I)
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have HE := norm_eval_cosine_substitution_le hP hB₀ hB hw
  have Hcos : Complex.cos z = (w+w⁻¹)/2 := by
    unfold Complex.cos w
    rw [neg_mul,Complex.exp_neg]
  have hwNorm : ‖w‖ = Real.exp (-z.im) := by
    simp [w,Complex.norm_exp,Complex.mul_re]
  have hiNorm : ‖w‖⁻¹ = Real.exp z.im := by
    rw [hwNorm,Real.exp_neg,inv_inv]
  rw [Hcos, show a+b*((w+w⁻¹)/2)=a+b/2*(w+w⁻¹) by ring]
  refine HE.trans ?_
  rw [hiNorm,hwNorm,Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ hB₀
  apply pow_le_pow_left₀ ((Real.exp_pos _).le.trans (le_max_left _ _)) _ _
  exact max_le
    (Real.exp_le_exp.mpr (neg_le_abs _))
    (Real.exp_le_exp.mpr (le_abs_self _))

private theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  have h : Real.exp 1 ≤ (11/4:ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  exact (mul_le_mul h h (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- A convenient form of the second-derivative bound for the Schur
interpolator. The factor 4 is less sharp than Bernstein's factor 1,
but is obtained directly by Cauchy's estimate at radius 2/n. -/
theorem norm_iteratedDeriv_two_eval_complex_cos_le {P : ℂ[X]} {n : ℕ}
    (hn : 0 < n) (hP : P.natDegree ≤ n) {a b : ℂ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ t : ℝ, |t| ≤ 1 → ‖P.eval (a+b*(t:ℂ))‖ ≤ B) (θ : ℝ) :
    ‖iteratedDeriv 2 (fun z : ℂ => P.eval (a+b*Complex.cos z)) (θ:ℂ)‖ ≤
      4*(n:ℝ)^2*B := by
  let f (z : ℂ) := P.eval (a+b*Complex.cos z)
  let R : ℝ := 2/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : ∀ z ∈ Metric.sphere (θ:ℂ) R, ‖f z‖ ≤ B*8 := by
    intro z hz
    have HR : ‖z-(θ:ℂ)‖ = R := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    have H : |z.im| ≤ R := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero,HR] using
        (Complex.abs_im_le_norm (z-(θ:ℂ)))
    have hh : (n:ℝ)*|z.im| ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_left H hn'.le
      have hR' : (n:ℝ)*R = 2 := by dsimp [R]; field_simp [hn'.ne']
      rwa [hR'] at hh
    exact (norm_eval_complex_cos_le hP hB₀ hB z).trans (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr hh).trans exp_two_le_eight) hB₀)
  have hd : Differentiable ℂ f := by
    unfold f
    exact P.differentiable.comp ((Complex.differentiable_cos.const_mul b).const_add a)
  have HE := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hd.diffContOnCl hC
  refine HE.trans_eq ?_
  norm_num [R]
  field_simp [hn'.ne'] <;> ring

#print axioms norm_eval_complex_cos_le
#print axioms norm_iteratedDeriv_two_eval_complex_cos_le

end Nuttall
