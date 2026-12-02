import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall

open Polynomial Set
open scoped Polynomial

private theorem abs_eval_derivative_at_one_le_degree_sq {P : ℝ[X]} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ t ∈ Icc (-1:ℝ) 1, |P.eval t| ≤ 1) :
    |P.derivative.eval 1| ≤ (n:ℝ)^2 := by
  have B {Q : ℝ[X]} (hd : Q.natDegree ≤ n)
      (hq : ∀ t ∈ Icc (-1:ℝ) 1, |Q.eval t| ≤ 1) :
      Q.derivative.eval 1 ≤ (n:ℝ)^2 := by
    have H := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
      (k := 1) (x := 1) le_rfl (natDegree_le_iff_degree_le.mp hd) hq
    simpa [Polynomial.Chebyshev.derivative_T_eval_one] using H
  apply abs_le.mpr
  have hN := B (Q := -P) (by simpa using hdeg) (by
    intro t ht
    simpa using hP t ht)
  exact ⟨by simpa using (neg_le_neg hN), B hdeg hP⟩

/-- A pointwise Markov-type bound on the unit interval. Use the longer
subinterval with the point as endpoint and the extremal endpoint inequality
already proved for Chebyshev polynomials in Mathlib. -/
theorem abs_eval_derivative_le_on_unit {P : ℝ[X]} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ t ∈ Icc (0:ℝ) 1, |P.eval t| ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |P.derivative.eval x| ≤ 4*(n:ℝ)^2 := by
  obtain ⟨a,b,hab,hb,himage⟩ : ∃ a b : ℝ, a+b=x ∧ 1/4 ≤ |b| ∧
      ∀ t ∈ Icc (-1:ℝ) 1, a+b*t ∈ Icc (0:ℝ) 1 := by
    by_cases h : (1:ℝ)/2 ≤ x
    · refine ⟨x/2,x/2,by ring,by rw [abs_of_nonneg (by linarith)]; linarith,
        fun t ht => ?_⟩
      have ht₀ := ht.1
      have ht₁ := ht.2
      have hh := hx.2
      have hh' : 0 ≤ x/2 := by linarith
      have H := mul_le_mul_of_nonneg_left ht₀ hh'
      have J := mul_le_mul_of_nonneg_left ht₁ hh'
      exact ⟨by linarith, by linarith⟩
    · refine ⟨(1+x)/2,-(1-x)/2,by ring,by rw [abs_of_nonpos (by linarith)]; linarith,
        fun t ht => ?_⟩
      have ht₀ := ht.1
      have ht₁ := ht.2
      have hh := hx.1
      have hh' : -(1-x)/2 ≤ 0 := by linarith
      have H := mul_le_mul_of_nonpos_left ht₀ hh'
      have J := mul_le_mul_of_nonpos_left ht₁ hh'
      exact ⟨by linarith, by linarith⟩
  let L : ℝ[X] := C b*X+C a
  let Q := P.comp L
  have hL : L.natDegree ≤ 1 := natDegree_le_iff_degree_le.mpr degree_linear_le
  have hQ : Q.natDegree ≤ n :=
    natDegree_comp_le.trans (by simpa only [mul_one] using mul_le_mul hdeg hL (Nat.zero_le _) (Nat.zero_le _))
  have hQb : ∀ t ∈ Icc (-1:ℝ) 1, |Q.eval t| ≤ 1 := by
    intro t ht
    simpa only [Q, L, eval_comp, eval_add, eval_mul, eval_C, eval_X, add_comm (b*t) a]
      using hP (a+b*t) (himage t ht)
  have he : Q.derivative.eval 1 = P.derivative.eval x*b := by
    unfold Q
    rw [derivative_comp]
    simp only [L, eval_mul, eval_comp, eval_add, eval_C, eval_X, mul_one, derivative_add,
      derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero]
    rw [add_comm b a, hab, mul_comm]
  have HS := abs_eval_derivative_at_one_le_degree_sq hQ hQb
  rw [he, abs_mul] at HS
  have HC := mul_le_mul_of_nonneg_left hb (abs_nonneg (P.derivative.eval x))
  linarith only [HS, HC]

/-- The derivative bound gives a certificate for every point of a cell
from the value computed at one endpoint. -/
theorem abs_eval_sub_eval_le_on_unit {P : ℝ[X]} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hP : ∀ t ∈ Icc (0:ℝ) 1, |P.eval t| ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |P.eval b-P.eval a| ≤ 4*(n:ℝ)^2*(b-a) := by
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := P.eval) (f' := P.derivative.eval) (a := a) (b := b) (C := 4*(n:ℝ)^2)
    (fun t _ => (P.hasDerivAt t).hasDerivWithinAt)
    (fun t ht => by
      simpa only [Real.norm_eq_abs] using abs_eval_derivative_le_on_unit hdeg hP
        (show t ∈ Icc (0:ℝ) 1 from ⟨ha.trans ht.1,ht.2.le.trans hb⟩))
    b ⟨hab,le_rfl⟩
  simpa only [Real.norm_eq_abs] using H

#print axioms abs_eval_derivative_le_on_unit
#print axioms abs_eval_sub_eval_le_on_unit

end Nuttall
