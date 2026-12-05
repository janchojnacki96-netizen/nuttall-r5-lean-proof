import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

namespace Nuttall

open Polynomial Set
open scoped Polynomial BigOperators

/-- Clear the denominators of the complexified cosine substitution
by multiplying by the n-th power of the unit-circle variable. -/
noncomputable def polynomialCosineLift (P : ℂ[X]) (n : ℕ) (a b : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1), C (P.coeff j)*X^(n-j)*
    (C a*X+C (b/2)*(X^2+1))^j

theorem eval_polynomialCosineLift {P : ℂ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (polynomialCosineLift P n a b).eval z =
      z^n * P.eval (a+b/2*(z+z⁻¹)) := by
  unfold polynomialCosineLift
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_one,Finset.mul_sum]
  have H : a*z+b/2*(z^2+1) = z*(a+b/2*(z+z⁻¹)) := by
    field_simp [hz] <;> ring
  simp only [H,mul_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show P.coeff j*z^(n-j)*(z^j*(a+b/2*(z+z⁻¹))^j) =
    z^(n-j)*z^j*(P.coeff j*(a+b/2*(z+z⁻¹))^j) by ring, ← pow_add, Nat.sub_add_cancel hj']

theorem norm_eval_cosineLift_on_disk {P : ℂ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    {a b : ℂ} {B : ℝ} (hB : ∀ t : ℝ, |t| ≤ 1 → ‖P.eval (a+b*(t:ℂ))‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(polynomialCosineLift P n a b).eval z‖ ≤ B := by
  let Q := polynomialCosineLift P n a b
  have hD : Differentiable ℂ (fun w : ℂ => Q.eval w) := Q.differentiable
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=Metric.ball (0:ℂ) 1)
    Metric.isBounded_ball hD.diffContOnCl _ _
  · intro w hw
    have H := Metric.frontier_ball_subset_sphere hw
    have hw₁ : ‖w‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using H
    have hw₀ : w ≠ 0 := by intro h; simp [h] at hw₁
    have hinv : w⁻¹ = (starRingEnd ℂ) w := by
      rw [RCLike.inv_def, hw₁, one_pow, inv_one]
      simp
    rw [show Q = polynomialCosineLift P n a b by rfl,eval_polynomialCosineLift hP a b hw₀,
      hinv,RCLike.add_conj]
    change ‖w^n * P.eval (a+b/2*(2*(w.re:ℂ)))‖ ≤ B
    rw [show a+b/2*(2*(w.re:ℂ)) = a+b*(w.re:ℂ) by ring]
    simp only [norm_mul,norm_pow,hw₁,one_pow,one_mul]
    exact hB w.re ((Complex.abs_re_le_norm w).trans_eq hw₁)
  · rw [closure_ball _ one_ne_zero]
    simpa [Metric.mem_closedBall,dist_zero_right] using hz

/-- Extension estimate for a degree-n polynomial composed with cosine.
For z outside the unit circle the same lift at z⁻¹ suffices. -/
theorem norm_eval_cosine_substitution_le {P : ℂ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    {a b : ℂ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ t : ℝ, |t| ≤ 1 → ‖P.eval (a+b*(t:ℂ))‖ ≤ B)
    {z : ℂ} (hz : z ≠ 0) :
    ‖P.eval (a+b/2*(z+z⁻¹))‖ ≤ B*(max ‖z‖ ‖z‖⁻¹)^n := by
  have H {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ ≤ 1) :
      ‖P.eval (a+b/2*(w+w⁻¹))‖ ≤ B*(‖w‖⁻¹)^n := by
    have HH := norm_eval_cosineLift_on_disk hP hB h
    rw [eval_polynomialCosineLift hP a b hw,norm_mul,norm_pow] at HH
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw) _)).2 (by simpa only [mul_comm] using HH)
  by_cases hh : ‖z‖ ≤ 1
  · exact (H hz hh).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) hB₀)
  · have hi : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hz)]
      exact (lt_of_not_ge hh).le
    have J := H (inv_ne_zero hz) hi
    simp only [norm_inv, inv_inv, add_comm z⁻¹ z] at J
    exact J.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) hB₀)

#print axioms norm_eval_cosine_substitution_le

end Nuttall
