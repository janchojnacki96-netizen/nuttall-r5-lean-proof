import Nuttall.ShiftCoefficientFormula
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.BigOperators

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- An unnormalized integer polynomial for a raw shift coefficient.
The variable is in units of S, so no rounding occurs during evaluation. -/
noncomputable def scaledShiftCoeffPolynomial (S M i j : ℕ) : ℤ[X] :=
  C (M.choose i:ℤ) * ∑ l ∈ Finset.HasAntidiagonal.antidiagonal j,
    (X^(i-l.1) * (-(C (S:ℤ)+X))^l.1 * C (i.choose l.1:ℤ)) *
      ((C (S:ℤ)-X)^(M-i-l.2) * X^l.2 * C ((M-i).choose l.2:ℤ))

private theorem bilinearCoeff_scale_all (M i j : ℕ) (s a b c e : ℝ) :
    bilinearCoeff M (s*a) (s*b) (s*c) (s*e) i j =
      s^M * bilinearCoeff M a b c e i j := by
  have H : bilinearPolynomial (s*a) (s*b) (s*c) (s*e) =
      C (C s) * bilinearPolynomial a b c e := by
    unfold bilinearPolynomial
    rw [mul_add,C_mul_monomial,← map_mul]
    congr 1
    · congr 1
      simp only [map_mul]
      ring
    · congr 1
      simp only [map_mul]
      ring
  unfold bilinearCoeff
  rw [H, mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_C_mul]

theorem eval_scaledShiftCoeffPolynomial (S M i j : ℕ) (d : ℝ) :
    (scaledShiftCoeffPolynomial S M i j).eval₂ (Int.castRingHom ℝ) ((S:ℝ)*d) =
      (S:ℝ)^M * bilinearCoeff M (1-d) d d (-(1+d)) i j := by
  rw [← bilinearCoeff_scale_all]
  rw [bilinearCoeff_eq_chooseSum]
  simp only [scaledShiftCoeffPolynomial, eval₂_mul, eval₂_finsetSum, eval₂_pow, eval₂_add,
    eval₂_sub, eval₂_neg, eval₂_C, eval₂_X, Int.coe_castRingHom, Int.cast_natCast]
  rw [show (S:ℝ)*(1-d) = (S:ℝ)-(S:ℝ)*d by ring,
    show (S:ℝ)*(-(1+d)) = -((S:ℝ)+(S:ℝ)*d) by ring]

private theorem natDegree_scaledShiftCoeffPolynomial_term {S M i a b : ℕ} (hi : i ≤ M) :
    ((X^(i-a) * (-(C (S:ℤ)+X))^a * C (i.choose a:ℤ)) *
      ((C (S:ℤ)-X)^(M-i-b) * X^b * C ((M-i).choose b:ℤ)) : ℤ[X]).natDegree ≤ M := by
  by_cases ha : a ≤ i
  · by_cases hb : b ≤ M-i
    · have hL : (-(C (S:ℤ)+X) : ℤ[X]).natDegree ≤ 1 := by
        rw [natDegree_neg, add_comm, ← one_mul (X : ℤ[X]), ← C_1]
        exact natDegree_linear_le
      have hR : (C (S:ℤ)-X : ℤ[X]).natDegree ≤ 1 := by
        rw [sub_eq_add_neg, add_comm, ← neg_one_mul (X : ℤ[X]), ← C_1, ← map_neg]
        exact natDegree_linear_le
      have hpowL : ((-(C (S:ℤ)+X))^a : ℤ[X]).natDegree ≤ a := by
        exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left a hL)
      have hpowR : ((C (S:ℤ)-X)^(M-i-b) : ℤ[X]).natDegree ≤ M-i-b := by
        exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (M-i-b) hR)
      have h1 : (X^(i-a) * (-(C (S:ℤ)+X))^a * C (i.choose a:ℤ) : ℤ[X]).natDegree ≤ i := by
        refine natDegree_mul_le.trans ?_
        simp only [natDegree_C, add_zero]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        omega
      have h2 : ((C (S:ℤ)-X)^(M-i-b) * X^b * C ((M-i).choose b:ℤ) : ℤ[X]).natDegree ≤ M-i := by
        refine natDegree_mul_le.trans ?_
        simp only [natDegree_C, add_zero]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_X_pow]
        omega
      exact natDegree_mul_le.trans (by omega)
    · simp [Nat.choose_eq_zero_of_lt (by omega : M-i < b)]
  · simp [Nat.choose_eq_zero_of_lt (by omega : i < a)]

theorem natDegree_scaledShiftCoeffPolynomial {S M i j : ℕ} (hi : i ≤ M) :
    (scaledShiftCoeffPolynomial S M i j).natDegree ≤ M := by
  unfold scaledShiftCoeffPolynomial
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_C, zero_add]
  apply natDegree_sum_le_of_forall_le
  intro l _
  exact natDegree_scaledShiftCoeffPolynomial_term hi

private theorem coeff_intLinearPower (a b : ℤ) (n i : ℕ) :
    ((C a+C b*X)^n : ℤ[X]).coeff i = a^(n-i)*b^i*(n.choose i:ℤ) := by
  rw [add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← map_pow, ← C_eq_natCast]
  simp only [mul_assoc (C _), coeff_C_mul, coeff_mul_C]
  rw [Finset.sum_eq_single i]
  · simp only [coeff_X_pow_self]
    ring
  · intro j _ hij
    simp [coeff_X_pow,hij.symm]
  · intro hi
    have := Nat.choose_eq_zero_of_lt
      (by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hi : n < i)
    simp [this]

/-- Executable coefficient extraction from the scaled raw polynomial.
This uses only plain integer arithmetic and finite binomial sums. -/
def scaledShiftCoeffInt (S M i j q : ℕ) : ℤ :=
  (M.choose i:ℤ)*∑ l ∈ Finset.HasAntidiagonal.antidiagonal j,
    let e := i-l.1+l.2
    let m := M-i-l.2
    if e ≤ q then
      (i.choose l.1:ℤ)*((M-i).choose l.2:ℤ)*(-1:ℤ)^l.1 *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (q-e),
          (l.1.choose p.1:ℤ)*(m.choose p.2:ℤ)*(-1:ℤ)^p.2*
            (S:ℤ)^(l.1-p.1)*(S:ℤ)^(m-p.2)
    else 0

theorem scaledShiftCoeffInt_eq_coeff (S M i j q : ℕ) :
    scaledShiftCoeffInt S M i j q = (scaledShiftCoeffPolynomial S M i j).coeff q := by
  unfold scaledShiftCoeffInt scaledShiftCoeffPolynomial
  rw [coeff_C_mul,finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  dsimp only
  let e := i-l.1+l.2
  let m := M-i-l.2
  let A : ℤ[X] := C (S:ℤ)+X
  let B : ℤ[X] := C (S:ℤ)-X
  let c : ℤ := (i.choose l.1:ℤ)*((M-i).choose l.2:ℤ)*(-1:ℤ)^l.1
  have H :
      (X^(i-l.1) * (-(C (S:ℤ)+X))^l.1 * C (i.choose l.1:ℤ)) *
        ((C (S:ℤ)-X)^(M-i-l.2) * X^l.2 * C ((M-i).choose l.2:ℤ)) =
        C c * (X^e * (A^l.1 * B^m)) := by
    dsimp [c,e,m,A,B]
    rw [map_mul,map_mul,map_pow,map_neg,map_one,neg_eq_neg_one_mul,mul_pow,pow_add]
    ring
  rw [H,coeff_C_mul,coeff_X_pow_mul']
  change _ = c * _
  by_cases h : e ≤ q
  · have h' : i-l.1+l.2 ≤ q := h
    simp only [h,h',ite_true]
    congr 1
    rw [coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    have HA : A = C (S:ℤ)+C 1*X := by simp [A]
    have HB : B = C (S:ℤ)+C (-1)*X := by simp [B,sub_eq_add_neg]
    rw [HA,HB,coeff_intLinearPower,coeff_intLinearPower]
    simp only [one_pow,mul_one]
    ring
  · simp [h,e]

#print axioms eval_scaledShiftCoeffPolynomial
#print axioms natDegree_scaledShiftCoeffPolynomial
#print axioms scaledShiftCoeffInt_eq_coeff

end Nuttall
