import Nuttall.WitnessNegativePolynomialInteger
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic

namespace Nuttall

open Polynomial
open scoped Polynomial

private def negJetInitial (j : ℕ) : ℤ :=
  (if j = 2 then 2 else 0) - (if j = 1 then 3 else 0)

private def negJetNext (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => -s 0
  | j+1 => 4*s j-(1+4*((j+1:ℕ):ℤ))*s (j+1)

/-- Dense exact signed coefficients, computed in quadratic rather than
exponential time. A new coefficient is introduced at each derivative. -/
def witnessNegJetCoefficients : ℕ → Array ℤ
  | 0 => Array.ofFn (n := 3) fun i => negJetInitial i
  | k+1 =>
      let a := witnessNegJetCoefficients k
      Array.ofFn (n := k+4) fun i => negJetNext (fun j => a[j]?.getD 0) i

@[simp] theorem witnessNegJetCoefficients_size (k : ℕ) :
    (witnessNegJetCoefficients k).size = k+3 := by
  cases k <;> simp only [witnessNegJetCoefficients,Array.size_ofFn,Nat.succ_add]

private theorem negJetInitial_eq (j : ℕ) :
    negJetInitial j = (witnessNegJetPolynomial 0).coeff j := by
  simp only [negJetInitial,witnessNegJetPolynomial,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X]

private theorem witnessNegJetCoeff_eq_zero (k j : ℕ) (hj : k+2 < j) :
    (witnessNegJetPolynomial k).coeff j = 0 := by
  induction k generalizing j with
  | zero =>
    rw [← negJetInitial_eq]
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ 2 := by omega
    simp [negJetInitial,h1,h2]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [witnessNegJetPolynomial_coeff_succ, ih j (by omega), ih (j+1) (by omega)]
      simp

private theorem getD_ofFn_in {m j : ℕ} (f : Fin m → ℤ) (hj : j<m) :
    ((Array.ofFn f)[j]?).getD 0 = f ⟨j,hj⟩ := by
  have ha : j < (Array.ofFn f).size := by simpa
  rw [Array.getElem?_eq_getElem ha,Array.getElem_ofFn] <;> rfl

theorem witnessNegJetCoefficients_get (k j : ℕ) :
    ((witnessNegJetCoefficients k)[j]?).getD 0 =
      (witnessNegJetPolynomial k).coeff j := by
  induction k generalizing j with
  | zero =>
    by_cases hj : j < 3
    · rw [witnessNegJetCoefficients,getD_ofFn_in _ hj]
      exact negJetInitial_eq j
    · have hsize : (witnessNegJetCoefficients 0).size ≤ j := by
        rw [witnessNegJetCoefficients_size]; omega
      rw [Array.getElem?_eq_none hsize,witnessNegJetCoeff_eq_zero 0 j (by omega)] <;> rfl
  | succ k ih =>
    by_cases hj : j < k+4
    · rw [witnessNegJetCoefficients,getD_ofFn_in _ hj]
      cases j with
      | zero => rw [witnessNegJetPolynomial_coeff_zero]; exact congrArg Neg.neg (ih 0)
      | succ j =>
        change 4*((witnessNegJetCoefficients k)[j]?).getD 0-
          (1+4*((j+1:ℕ):ℤ))*((witnessNegJetCoefficients k)[j+1]?).getD 0 = _
        rw [ih,ih,witnessNegJetPolynomial_coeff_succ]
    · have hsize : (witnessNegJetCoefficients (k+1)).size ≤ j := by
        rw [witnessNegJetCoefficients_size]; omega
      rw [Array.getElem?_eq_none hsize,witnessNegJetCoeff_eq_zero (k+1) j (by omega)] <;> rfl

theorem witnessNegJetPolynomial_eval₂ (k : ℕ) (x : ℝ) :
    (witnessNegJetPolynomial k).eval₂ (Int.castRingHom ℝ) x =
      ∑ j ∈ Finset.range (k+3),
        ((((witnessNegJetCoefficients k)[j]?).getD 0 : ℤ) : ℝ)*x^j := by
  have hdeg : (witnessNegJetPolynomial k).natDegree ≤ k+2 :=
    natDegree_le_iff_coeff_eq_zero.mpr (witnessNegJetCoeff_eq_zero k)
  rw [eval₂_eq_sum_range' _ (n := k+3) (by omega) x]
  simp only [witnessNegJetCoefficients_get] <;> rfl

#print axioms witnessNegJetCoefficients_get
#print axioms witnessNegJetPolynomial_eval₂

end Nuttall
