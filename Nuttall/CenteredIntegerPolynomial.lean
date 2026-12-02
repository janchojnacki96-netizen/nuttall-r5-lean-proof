import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- Absolute bound for the nonconstant part of an exact integer Taylor expansion.
The radius and all powers are integer-valued; the point being enclosed is real. -/
def centeredIntegerRemainder (A : ℕ → ℤ) (m R : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (A (j+1)).natAbs * R^(j+1)

theorem eval₂_sub_eval_center_le_integerRemainder {P : ℤ[X]} {c : ℤ} {m R : ℕ}
    (hdeg : P.natDegree ≤ m) {x : ℝ} (hx : |x-(c:ℝ)| ≤ R) :
    |P.eval₂ (Int.castRingHom ℝ) x - ((P.eval c:ℤ):ℝ)| ≤
      centeredIntegerRemainder (P.taylor c).coeff m R := by
  let Q := P.taylor c
  let y : ℝ := x-(c:ℝ)
  let f := Int.castRingHom ℝ
  have hdegQ : Q.natDegree < m+1 := by simpa [Q] using Nat.lt_succ_of_le hdeg
  have he : Q.eval₂ f y = P.eval₂ f x := by
    have H := Polynomial.taylor_eval (f c) (P.map f) y
    rw [← Polynomial.map_taylor, Polynomial.eval_map, Polynomial.eval_map] at H
    simpa only [Q, y, f, Int.coe_castRingHom, sub_add_cancel] using H
  have hsum' := eval₂_eq_sum_range' f hdegQ y
  rw [he, Finset.sum_range_succ'] at hsum'
  simp only [pow_zero, mul_one, Q, taylor_coeff_zero, f, Int.coe_castRingHom] at hsum'
  rw [hsum']
  have hdrop :
      (∑ j ∈ Finset.range m, (((P.taylor c).coeff (j+1)):ℝ) * y^(j+1)) +
        ((P.eval c:ℤ):ℝ) - ((P.eval c:ℤ):ℝ) =
      ∑ j ∈ Finset.range m, (((P.taylor c).coeff (j+1)):ℝ) * y^(j+1) := by
    exact add_sub_cancel_right _ _
  rw [hdrop]
  unfold centeredIntegerRemainder
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_pow]
  simpa only [Nat.cast_natAbs, Int.cast_abs] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hx (j+1))
      (abs_nonneg (((P.taylor c).coeff (j+1)):ℝ))

/-- Exact, executable translation of a coefficient array by an integer
center. `A` contains coefficients of the polynomial before translation. -/
def centeredIntegerCoeff (A : ℕ → ℤ) (m : ℕ) (c : ℤ) (j : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (m-j+1), (Nat.choose (q+j) j:ℤ)*A (q+j)*c^q

theorem centeredIntegerCoeff_eq_taylor {P : ℤ[X]} {m : ℕ}
    (hdeg : P.natDegree ≤ m) (c : ℤ) (j : ℕ) :
    centeredIntegerCoeff P.coeff m c j = (P.taylor c).coeff j := by
  rw [taylor_coeff, eval_eq_sum_range' (n := m-j+1)
    (Nat.lt_succ_of_le ((natDegree_hasseDeriv_le P j).trans (Nat.sub_le_sub_right hdeg _)))]
  simp only [centeredIntegerCoeff, hasseDeriv_coeff]

#print axioms eval₂_sub_eval_center_le_integerRemainder
#print axioms centeredIntegerCoeff_eq_taylor

end Nuttall
