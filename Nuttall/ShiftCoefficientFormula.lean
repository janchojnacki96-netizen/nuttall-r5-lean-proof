import Nuttall.ShiftCorrection

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

private theorem coeff_linearPower (a b : ℝ) (n i : ℕ) :
    ((C a+C b*X)^n).coeff i = a^(n-i)*b^i*(n.choose i:ℝ) := by
  rw [add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← map_pow, ← C_eq_natCast]
  simp only [mul_assoc (C _), coeff_C_mul, coeff_mul_C]
  rw [Finset.sum_eq_single i]
  · simp only [coeff_X_pow_self]
    ring
  · intro j _ hij
    simp [coeff_X_pow, hij.symm]
  · intro hi
    have := Nat.choose_eq_zero_of_lt (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hi : n < i)
    simp [this]

/-- A finite binomial sum for evaluating the two-variable coefficient. -/
theorem bilinearCoeff_eq_chooseSum (M i j : ℕ) (a b c e : ℝ) :
    bilinearCoeff M a b c e i j = (M.choose i:ℝ)*
      ∑ l ∈ Finset.HasAntidiagonal.antidiagonal j,
        (c^(i-l.1)*e^l.1*(i.choose l.1:ℝ))*
          (a^(M-i-l.2)*b^l.2*((M-i).choose l.2:ℝ)) := by
  rw [bilinearCoeff, coeff_bilinearPolynomial_pow, coeff_mul_C, coeff_mul, mul_comm]
  simp only [coeff_linearPower]

/-- In the unnormalized coefficients the correction takes two prefix sums. -/
theorem correctedShiftCore_apply_chooseSums {M k : ℕ} (hk : k ≤ M+1)
    (u d : ℝ) (i j : Fin k) :
    let P (a b : ℕ) := bilinearCoeff M (1-d) d d (-(1+d)) a b
    correctedShiftCore M k u d i j =
      (P i.val j.val-u/((M:ℝ)+1)*
        ((∑ l ∈ Finset.range (i.val+1), P (i.val-l) j.val)+
         (∑ l ∈ Finset.range (j.val+1), P i.val (j.val-l))-
         (1+d)*P i.val j.val)) /
        Real.sqrt ((M.choose i.val:ℝ)*M.choose j.val) := by
  let P := (bilinearPolynomial (1-d) d d (-(1+d)))^M
  have hC := normalized_shifted_polynomial_with_correction (M := M) (k := k) hk u d
  change normalizedShiftCoefficients M k
    (P-C (C (u/((M:ℝ)+1)))*(shiftCorrectionMultiplier k d*P)) = correctedShiftCore M k u d at hC
  rw [← hC]
  simp only [normalizedShiftCoefficients, Matrix.of_apply, coeff_sub, coeff_C_mul,
    shiftCorrectionMultiplier, add_mul, sub_mul, coeff_add, coeff_shiftGeometricPrefix_mul _ i.isLt,
    coeff_shiftGeometricPrefix_mul _ j.isLt, finsetSum_coeff]
  rfl

end Nuttall
