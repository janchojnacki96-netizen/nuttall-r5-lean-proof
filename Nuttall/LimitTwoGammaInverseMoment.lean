import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith

/-! Exact integration by parts for the inverse gamma moment in §4.3. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter Polynomial
open scoped BigOperators Topology

noncomputable def polyGammaIntegral (B : ℝ) (P : Polynomial ℝ) (n : ℕ) : ℝ :=
  ∫ y in Ioi B, y^n * P.eval y * Real.exp (-y)

theorem integrableOn_eval_mul_exp_neg (P : Polynomial ℝ) {B : ℝ} (hB : 0 ≤ B) :
    IntegrableOn (fun y : ℝ => P.eval y * Real.exp (-y)) (Ioi B) := by
  apply IntegrableOn.mono_set _ (Ioi_subset_Ioi hB)
  induction P using Polynomial.induction_on' with
  | monomial n c =>
    have H := Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)
    have E : IntegrableOn (fun y : ℝ => y^n * Real.exp (-y)) (Ioi 0) := by
      simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using H
    simp only [Polynomial.eval_monomial, mul_assoc]
    exact E.const_mul c
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact hp.add hq

theorem polyGamma_integrable (P : Polynomial ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    IntegrableOn (fun y : ℝ => y^n * P.eval y * Real.exp (-y)) (Ioi B) := by
  have E (y : ℝ) : (Polynomial.X^n * P).eval y = y^n * P.eval y := by simp
  have H := integrableOn_eval_mul_exp_neg (Polynomial.X^n * P) hB
  simp_rw [E] at H
  exact H

/-- Keeping the boundary term gives the exact recurrence, even for
signed polynomials. Here n+1 is the manuscript's L. -/
theorem polyGammaIntegral_succ_sub (B : ℝ) (hB : 0 ≤ B) (P : Polynomial ℝ) (n : ℕ) :
    polyGammaIntegral B P (n+1) - (n+1 : ℝ)*polyGammaIntegral B P n =
      B^(n+1) * P.eval B * Real.exp (-B) + polyGammaIntegral B P.derivative (n+1) := by
  let Q : Polynomial ℝ := Polynomial.X^(n+1) * P
  let F (y : ℝ) := Q.eval y * Real.exp (-y)
  let a (y : ℝ) := y^(n+1) * P.eval y * Real.exp (-y)
  let h (y : ℝ) := y^n * P.eval y * Real.exp (-y)
  let d (y : ℝ) := y^(n+1) * P.derivative.eval y * Real.exp (-y)
  have hQ (y : ℝ) : HasDerivAt F ((n+1 : ℝ)*h y + d y - a y) y := by
    have H : HasDerivAt F (Q.derivative.eval y * Real.exp (-y) +
        Q.eval y * (Real.exp (-y) * -1)) y :=
      (Q.hasDerivAt y).mul ((hasDerivAt_id y).neg.exp)
    have E : Q.derivative.eval y * Real.exp (-y) + Q.eval y * (Real.exp (-y) * -1) =
        (n+1 : ℝ)*h y + d y - a y := by
      simp only [Q, a, h, d, Polynomial.derivative_mul, Polynomial.derivative_X_pow_succ,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    rwa [E] at H
  have hint : IntegrableOn (fun y => (n+1 : ℝ)*h y + d y - a y) (Ioi B) :=
    (((polyGamma_integrable P n hB).const_mul _).add
      (polyGamma_integrable P.derivative (n+1) hB)).sub (polyGamma_integrable P (n+1) hB)
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa only [F, Real.exp_neg, div_eq_mul_inv] using Q.tendsto_div_exp_atTop
  have E := integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hQ y) hint hlim (a := B)
  have ha := polyGamma_integrable P (n+1) hB
  have hh := (polyGamma_integrable P n hB).const_mul ((n:ℝ)+1)
  have hd := polyGamma_integrable P.derivative (n+1) hB
  change (∫ x in Ioi B, (((fun y => (n+1:ℝ)*h y) + d) x - a x)) = _ at E
  rw [integral_sub (hh.add hd) ha] at E
  simp only [Pi.add_apply] at E
  rw [integral_add hh hd, integral_const_mul] at E
  change (n+1 : ℝ)*polyGammaIntegral B P n + polyGammaIntegral B P.derivative (n+1) -
      polyGammaIntegral B P (n+1) = 0-F B at E
  simp only [F, Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at E
  linarith

noncomputable def nodePolynomial {p : ℕ} (v : Fin p → ℝ) : Polynomial ℝ :=
  ∏ i : Fin p, (Polynomial.X - Polynomial.C (v i))

theorem nodePolynomial_eval {p : ℕ} (v : Fin p → ℝ) (y : ℝ) :
    (nodePolynomial v).eval y = ∏ i : Fin p, (y-v i) := by
  simp [nodePolynomial, Polynomial.eval_prod]

theorem nodePolynomial_derivative_nonneg {p : ℕ} (v : Fin p → ℝ) (y : ℝ)
    (hy : ∀ i, v i ≤ y) : 0 ≤ (nodePolynomial v).derivative.eval y := by
  have H := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin p)))
    (f := fun i y => y-v i) (f' := fun _ => (1:ℝ)) (x := y)
    (fun i _ => (hasDerivAt_id y).sub_const (v i))
  have J := (nodePolynomial v).hasDerivAt y
  simp_rw [nodePolynomial_eval] at J
  rw [J.unique H]
  simp only [smul_eq_mul, mul_one]
  exact Finset.sum_nonneg fun i _ =>
    Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hy j)

/-- In particular, H⁺/A⁺≤1/L if the upper moment is positive. -/
theorem polyGammaInverseMoment_mul_le {p : ℕ} (v : Fin p → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i, v i ≤ B) (n : ℕ) :
    (n+1 : ℝ)*polyGammaIntegral B (nodePolynomial v) n ≤
      polyGammaIntegral B (nodePolynomial v) (n+1) := by
  have hboundary : 0 ≤ B^(n+1) * (nodePolynomial v).eval B * Real.exp (-B) := by
    rw [nodePolynomial_eval]
    exact mul_nonneg (mul_nonneg (pow_nonneg hB _) (Finset.prod_nonneg fun i _ =>
      sub_nonneg.mpr (hv i))) (Real.exp_pos _).le
  have hint : 0 ≤ polyGammaIntegral B (nodePolynomial v).derivative (n+1) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro y hy
    exact mul_nonneg (mul_nonneg (pow_nonneg (hB.trans hy.le) _)
      (nodePolynomial_derivative_nonneg v y (fun i => (hv i).trans hy.le))) (Real.exp_pos _).le
  linarith [polyGammaIntegral_succ_sub B hB (nodePolynomial v) n]

#print axioms polyGammaIntegral_succ_sub
#print axioms nodePolynomial_derivative_nonneg
#print axioms polyGammaInverseMoment_mul_le
end Nuttall.LimitTwo
