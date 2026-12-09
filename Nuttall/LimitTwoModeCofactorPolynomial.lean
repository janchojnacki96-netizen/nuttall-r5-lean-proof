import Nuttall.LimitTwoGammaSmallPart
import Nuttall.LimitTwoGammaVandermondeIntegral
import Mathlib.Algebra.Polynomial.Roots

/-!
One variable row of the first-mode corrected Vandermonde. Its exact gamma
factor determines adjacent deleted-column minors without a comparison of
canonical weights.
-/

namespace Nuttall.LimitTwo

open Matrix Polynomial
open scoped BigOperators

/-- The unnormalized minor of p fixed nodes obtained by omitting column j
from the p+1 corrected monomials. -/
noncomputable def omittedModeMinor {p : ℕ} (u : Fin p → ℝ) (n : ℕ) (j : Fin (p+1)) : ℝ :=
  (Matrix.of fun (i k : Fin p) =>
    u i ^ (j.succAbove k).val * (1 - u i / (n+(j.succAbove k).val+1 : ℝ))).det

private noncomputable def signedOmittedMinor {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (j : Fin (p+1)) : ℝ := (-1 : ℝ)^(p+j.val) * omittedModeMinor u n j

/-- Polynomial determinant of the corrected system after appending one
variable node. The fixed nodes and omitted minors are unchanged. -/
noncomputable def omittedModePolynomial {p : ℕ} (u : Fin p → ℝ) (n : ℕ) : ℝ[X] :=
  (∑ j : Fin (p+1), monomial j.val (signedOmittedMinor u n j)) -
    ∑ j : Fin (p+1), monomial (j.val+1)
      (signedOmittedMinor u n j / (n+j.val+1 : ℝ))

theorem omittedModePolynomial_eval {p : ℕ} (u : Fin p → ℝ) (n : ℕ) (x : ℝ) :
    (omittedModePolynomial u n).eval x = (correctedVandermonde (Fin.snoc u x) n).det := by
  rw [Matrix.det_succ_row _ (Fin.last p)]
  unfold omittedModePolynomial
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have E : (correctedVandermonde (Fin.snoc u x) n).submatrix (Fin.last p).succAbove j.succAbove =
      Matrix.of (fun (i k : Fin p) => u i ^ (j.succAbove k).val *
        (1 - u i / (n+(j.succAbove k).val+1 : ℝ))) := by
    ext i k
    simp [correctedVandermonde, Fin.succAbove_last]
  rw [E]
  simp only [signedOmittedMinor, omittedModeMinor, correctedVandermonde, Fin.snoc_last, Fin.val_last]
  rw [pow_succ]
  ring

private theorem sum_coeff_present {p : ℕ} (f : Fin (p+1) → ℝ) (j : Fin (p+1)) :
    (∑ l : Fin (p+1), monomial l.val (f l)).coeff j.val = f j := by
  classical
  simp only [Polynomial.finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    have H : l.val ≠ j.val := fun e => hl (Fin.ext e)
    simp [H, Ne.symm H]
  · simp

private theorem sum_coeff_present_succ {p : ℕ} (f : Fin (p+1) → ℝ) (j : Fin (p+1)) :
    (∑ l : Fin (p+1), monomial (l.val+1) (f l)).coeff (j.val+1) = f j := by
  classical
  simp only [Polynomial.finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    have H : l.val ≠ j.val := fun e => hl (Fin.ext e)
    simp [H, Ne.symm H]
  · simp

theorem omittedModePolynomial_coeff_zero {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    (omittedModePolynomial u n).coeff 0 = (-1 : ℝ)^p * omittedModeMinor u n 0 := by
  unfold omittedModePolynomial
  have H := sum_coeff_present (signedOmittedMinor u n) (0 : Fin (p+1))
  change (∑ j : Fin (p+1), monomial j.val (signedOmittedMinor u n j)).coeff 0 = _ at H
  rw [Polynomial.coeff_sub, H]
  simp [Polynomial.finsetSum_coeff, coeff_monomial, signedOmittedMinor]

/-- At every interior coefficient the previous corrected column contributes
with the same final sign as the current column. Here j+1 ranges from 1 to p. -/
theorem omittedModePolynomial_coeff_succ {p : ℕ} (u : Fin p → ℝ) (n : ℕ) (j : Fin p) :
    (omittedModePolynomial u n).coeff (j.val+1) =
      (-1 : ℝ)^(p+j.val+1) *
        (omittedModeMinor u n j.succ + omittedModeMinor u n j.castSucc/(n+j.val+1 : ℝ)) := by
  unfold omittedModePolynomial
  rw [Polynomial.coeff_sub]
  have h₀ := sum_coeff_present (signedOmittedMinor u n) j.succ
  have h₁ := sum_coeff_present_succ
    (fun l => signedOmittedMinor u n l / (n+l.val+1 : ℝ)) j.castSucc
  simp only [Fin.val_succ, Fin.val_castSucc] at h₀ h₁
  rw [h₀, h₁]
  simp only [signedOmittedMinor, Fin.val_succ, Fin.val_castSucc]
  rw [show p+(j.val+1) = p+j.val+1 by omega, pow_succ]
  ring

/-- The final coefficient comes only from the linear correction to the
last column. Thus the finite system also has an exact terminal equation. -/
theorem omittedModePolynomial_coeff_top {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    (omittedModePolynomial u n).coeff (p+1) =
      -omittedModeMinor u n (Fin.last p) / (n+p+1 : ℝ) := by
  unfold omittedModePolynomial
  rw [Polynomial.coeff_sub]
  have h₁ := sum_coeff_present_succ
    (fun l => signedOmittedMinor u n l / (n+l.val+1 : ℝ)) (Fin.last p)
  simp only [Fin.val_last] at h₁
  rw [h₁]
  have h₀ : (∑ l : Fin (p+1), monomial l.val (signedOmittedMinor u n l)).coeff (p+1) = 0 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro l _
    simp [coeff_monomial, (Nat.ne_of_lt l.isLt).symm, Nat.ne_of_lt l.isLt]
  rw [h₀]
  simp only [signedOmittedMinor, Fin.val_last, zero_sub]
  rw [show p+p=2*p by omega, pow_mul]
  norm_num [neg_div]

/-- Product with constant term one, whose alternating coefficients encode
the inverse-node elementary symmetric functions plus the gamma inverse moment. -/
noncomputable def normalizedModeNodePolynomial {p : ℕ} (u : Fin p → ℝ) (α : ℝ) : ℝ[X] :=
  (∏ i : Fin p, (1 - C ((u i)⁻¹) * X)) * (1 - C α * X)

private theorem omittedMode_gamma_det {p : ℕ} (u : Fin p → ℝ) (n : ℕ) (x : ℝ) :
    ((n+(p+1)).factorial : ℝ) * (correctedVandermonde (Fin.snoc u x) n).det =
      (vandermonde u).det * (∏ i : Fin p, (x-u i)) *
        (polyGammaIntegral 0 (nodePolynomial u) (n+1) -
          x * polyGammaIntegral 0 (nodePolynomial u) n) := by
  rw [correctedVandermonde_det_gamma_factor, det_vandermonde_snoc]
  congr 1
  rw [← polyGammaIntegral_snoc_affine u x le_rfl n]
  unfold polyGammaIntegral
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  rw [nodePolynomial_eval]
  ring

/-- The constant term identifies the base omitted-column minor exactly.
No order or nonvanishing hypothesis is needed for this identity. -/
theorem omittedModeMinor_zero_eq_gamma {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    omittedModeMinor u n 0 =
      (vandermonde u).det * (∏ i : Fin p, u i) *
        polyGammaIntegral 0 (nodePolynomial u) (n+1) / ((n+(p+1)).factorial : ℝ) := by
  have H := omittedMode_gamma_det u n 0
  rw [← omittedModePolynomial_eval, ← Polynomial.coeff_zero_eq_eval_zero,
    omittedModePolynomial_coeff_zero] at H
  simp only [zero_sub, zero_mul, sub_zero, Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at H
  apply (eq_div_iff (by positivity : ((n+(p+1)).factorial : ℝ) ≠ 0)).mpr
  apply (mul_left_cancel₀ (pow_ne_zero p (by norm_num : (-1:ℝ) ≠ 0)))
  calc
    _ = ((n+(p+1)).factorial : ℝ) * ((-1:ℝ)^p * omittedModeMinor u n 0) := by ring
    _ = _ := H.trans (by ring)

/-- Exact normalized variable-row identity, without having to assume the
base minor is nonzero. The only required nonzero factors are the nodes and
the zeroth gamma coefficient A. -/
theorem omittedModePolynomial_eq_normalized {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (hu : ∀ i, u i ≠ 0)
    (hA : polyGammaIntegral 0 (nodePolynomial u) (n+1) ≠ 0) :
    let A := polyGammaIntegral 0 (nodePolynomial u) (n+1)
    let H := polyGammaIntegral 0 (nodePolynomial u) n
    omittedModePolynomial u n =
      C ((-1 : ℝ)^p * omittedModeMinor u n 0) * normalizedModeNodePolynomial u (H/A) := by
  intro A H
  let L := (vandermonde u).det * (∏ i : Fin p, -u i) * A /
    ((n+(p+1)).factorial : ℝ)
  let Q := normalizedModeNodePolynomial u (H/A)
  have he (x : ℝ) : (omittedModePolynomial u n).eval x = L * Q.eval x := by
    have hprod : (∏ i : Fin p, (x-u i)) =
        (∏ i : Fin p, -u i) * ∏ i : Fin p, (1 - (u i)⁻¹ * x) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp [hu i]
      <;> ring
    have hA' : A ≠ 0 := hA
    have hlin : A - x * H = A * (1 - (H / A) * x) := by
      field_simp [hA']
      <;> ring
    have h := omittedMode_gamma_det u n x
    change ((n+(p+1)).factorial : ℝ) * _ =
      (vandermonde u).det * (∏ i : Fin p, (x-u i)) * (A-x*H) at h
    rw [hprod, hlin] at h
    rw [omittedModePolynomial_eval]
    simp only [L, Q, normalizedModeNodePolynomial, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    apply (mul_left_cancel₀ (by positivity : ((n+(p+1)).factorial : ℝ) ≠ 0))
    rw [h]
    field_simp
    <;> ring
  have hpol : omittedModePolynomial u n = C L * Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have H' : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    apply H'.mono
    intro x _
    simpa only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_C] using he x
  have hc := congrArg (fun P : ℝ[X] => P.coeff 0) hpol
  simp only [omittedModePolynomial_coeff_zero, Polynomial.coeff_C_mul] at hc
  have hQ : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Q, normalizedModeNodePolynomial, Polynomial.eval_prod]
  rw [hQ, mul_one] at hc
  rw [hpol, ← hc]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.omittedModePolynomial_coeff_succ
#print axioms Nuttall.LimitTwo.omittedModePolynomial_coeff_top
#print axioms Nuttall.LimitTwo.omittedModePolynomial_eq_normalized
