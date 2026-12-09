import Nuttall.ShiftCoefficientFormula
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- The signed central entry in the zero-deficit case has the Bernstein
binomial form of the Legendre polynomial evaluated at `1 - 2*d^2`. -/
theorem shiftCore_last_diag_binomial (l : ℕ) (d : ℝ) :
    (shiftCore (2*l) (l+1) d * shiftSignMatrix (l+1)) (Fin.last l) (Fin.last l) =
      ∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)^2 * (-d^2)^(l-i) * (1-d^2)^i := by
  simp only [shiftSignMatrix, Matrix.mul_diagonal, shiftCore, Matrix.of_apply, Fin.val_last]
  have hchoose : (0:ℝ) < ((2*l).choose l:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : l ≤ 2*l)
  rw [Real.sqrt_mul_self hchoose.le, bilinearCoeff_eq_chooseSum, mul_div_cancel_left₀ _ hchoose.ne',
    show 2*l-l=l by omega, Finset.sum_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i ≤ l := by simpa using (Finset.mem_range.mp hi)
  have hdiff : l-(l-i) = i := by omega
  have hs : (l.choose (l-i):ℝ) = (l.choose i:ℝ) := by rw [Nat.choose_symm hil]
  change (d^(l-i)*(-(1+d))^i*(l.choose i:ℝ))*
    ((1-d)^(l-(l-i))*d^(l-i)*(l.choose (l-i):ℝ))*(-1:ℝ)^l = _
  rw [hdiff, hs]
  have ha : (1-d)^i * (-(1+d))^i * (-1:ℝ)^i = (1-d^2)^i := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hb : d^(l-i) * d^(l-i) * (-1:ℝ)^(l-i) = (-d^2)^(l-i) := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hsign : (-1:ℝ)^l = (-1)^i * (-1)^(l-i) := by
    rw [← pow_add, show i+(l-i)=l by omega]
  rw [← ha, ← hb, hsign]
  ring

/-- The Bernstein form of the shifted Legendre polynomial follows from
Leibniz's rule applied to the Rodrigues formula. -/
theorem shiftedLegendre_aeval_eq_bernstein (l : ℕ) (x : ℝ) :
    aeval x (shiftedLegendre l) =
      ∑ i ∈ Finset.range (l+1), (l.choose i:ℝ)^2 * (-x)^(l-i) * (1-x)^i := by
  apply mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero l : (l.factorial:ℝ) ≠ 0)
  calc
    _ = aeval x (derivative^[l] (((1-X)^l * X^l) : ℤ[X])) := by
      rw [mul_comm ((1-X)^l), ← factorial_mul_shiftedLegendre_eq]
      simp
    _ = ∑ i ∈ Finset.range (l+1), (l.factorial:ℝ) *
      ((l.choose i:ℝ)^2 * (-x)^(l-i) * (1-x)^i) := by
      rw [iterate_derivative_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hℓ : l-(l-i) = i := by omega
      have hc : l.choose (l-i) = l.choose i := Nat.choose_symm hi'
      have hf : (l.choose i:ℝ) * (i.factorial:ℝ) * ((l-i).factorial:ℝ) = l.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
      rw [show ((1-X)^l:ℤ[X]) = ((X:ℤ[X])^l).comp (1-X) by simp,
        iterate_derivative_comp_one_sub_X, iterate_derivative_X_pow_eq_C_mul,
        iterate_derivative_X_pow_eq_C_mul]
      simp only [nsmul_eq_mul, map_mul, map_pow, map_neg, map_one, aeval_natCast, aeval_comp,
        aeval_C, aeval_X, map_sub, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast,
        Nat.descFactorial_eq_factorial_mul_choose, hc, Nat.cast_mul, hℓ]
      rw [show -x = (-1:ℝ)*x by ring, mul_pow, ← hf]
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The signed center of the uncorrected matrix is the shifted Legendre
value needed in the Schur test at `p = k = r`. -/
theorem shiftCore_last_diag_eq_shiftedLegendre (l : ℕ) (d : ℝ) :
    (shiftCore (2*l) (l+1) d * shiftSignMatrix (l+1)) (Fin.last l) (Fin.last l) =
      aeval (d^2) (shiftedLegendre l) := by
  rw [shiftCore_last_diag_binomial, shiftedLegendre_aeval_eq_bernstein]

#print axioms shiftCore_last_diag_eq_shiftedLegendre

end Nuttall
