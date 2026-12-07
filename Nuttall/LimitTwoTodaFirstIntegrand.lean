import Nuttall.LimitTwoTodaFullMass
import Nuttall.AuxiliaryVandermonde
import Nuttall.TailMoments

/-! The exact algebraic normalization in the first-mode Andréief
integrand, before identifying it with the differentiated Hankel determinant. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Matrix
open scoped BigOperators Matrix

private theorem det_vandermonde_scale {p : ℕ} (u : Fin p → ℝ) (c : ℝ) :
    (vandermonde fun i => c*u i).det =
      c^(∑ i : Fin p, i.val) * (vandermonde u).det := by
  have E : (vandermonde fun i => c*u i)ᵀ =
      Matrix.of (fun i j => c^i.val * ((vandermonde u)ᵀ) i j) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.vandermonde_apply, mul_pow]
  rw [← Matrix.det_transpose (vandermonde fun i => c*u i), E, Matrix.det_mul_column,
    Matrix.det_transpose, Finset.prod_pow_eq_pow_sum]

/-- Factor the normalized power differences into the corrected
Vandermonde without dividing by any node or determinant. -/
theorem firstMode_weight_det {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    (Matrix.of (fun i j : Fin p => tailMomentWeight (n+j.val) (u i))).det =
      (∏ i : Fin p, u i^n) * (∏ j : Fin p, (((n+j.val).factorial : ℝ)⁻¹)) *
        (correctedVandermonde u n).det := by
  let V := correctedVandermonde u n
  let a (j : Fin p) := (((n+j.val).factorial : ℝ)⁻¹)
  have E : (Matrix.of (fun i j : Fin p => tailMomentWeight (n+j.val) (u i))) =
      Matrix.of (fun i j => (u i)^n * (Matrix.of (fun k l => a l*V k l)) i j) := by
    ext i j
    simp only [Matrix.of_apply]
    have hF : ((n+j.val).factorial:ℝ) ≠ 0 := by positivity
    have hK : (n+j.val+1:ℝ) ≠ 0 := by positivity
    unfold tailMomentWeight
    simp only [a, V, correctedVandermonde, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ, pow_add]
    field_simp
  rw [E, Matrix.det_mul_column, Matrix.det_mul_row]
  ring

/-- Signed derivative polynomials contribute only the positive constant
and the exponential Vandermonde in the first mode. -/
theorem firstMode_auxiliary_det {p : ℕ} (s : Fin p → ℝ) :
    (Matrix.of (fun i j : Fin p => auxiliarySummand 1 (s i) *
      (auxiliaryDerivativePolynomial j.val).eval (auxiliaryCoordinate 1 (s i)))).det =
      ((4:ℝ)^(∑ i : Fin p, i.val) * Real.pi^(p+∑ i : Fin p, i.val)) *
      ((vandermonde (fun i => Real.exp (4*s i))).det *
        ∏ i : Fin p, Real.exp (5*s i-Real.pi*Real.exp (4*s i))) := by
  rw [det_auxiliary_weighted_summands (fun _ => 1) s]
  have E (i : Fin p) : auxiliarySummand 1 (s i) =
      Real.pi * Real.exp (5*s i-Real.pi*Real.exp (4*s i)) := by
    simp only [auxiliarySummand, Nat.cast_one, one_pow, one_mul]
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have X : (fun i => auxiliaryCoordinate 1 (s i)) = fun i => Real.pi*Real.exp (4*s i) := by
    funext i
    simp [auxiliaryCoordinate]
  simp_rw [E, X, det_vandermonde_scale, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

/-- Constant multiplying the Γ-normalized density before the final
division by the factors 2^p and p! from Andréief. -/
noncomputable def firstModeDensityConstant (p n : ℕ) : ℝ :=
  (4:ℝ)^(∑ i : Fin p, i.val) * Real.pi^(p+∑ i : Fin p, i.val) *
    ∏ j : Fin p, (((n+j.val).factorial : ℝ)⁻¹)

theorem firstModeDensityConstant_pos (p n : ℕ) :
    0 < firstModeDensityConstant p n := by
  unfold firstModeDensityConstant
  exact mul_pos (mul_pos (by positivity) (pow_pos Real.pi_pos _))
    (Finset.prod_pos fun i _ => inv_pos.mpr (by positivity))

theorem firstMode_integrand_eq_density {p n : ℕ} (s : Fin p → ℝ) (t : ℝ)
    (hs : ∀ i, t ≤ s i) :
    (Matrix.of (fun i j : Fin p => tailMomentWeight (n+j.val) (s i-t))).det *
      (Matrix.of (fun i j : Fin p => auxiliarySummand 1 (s i) *
        (auxiliaryDerivativePolynomial j.val).eval (auxiliaryCoordinate 1 (s i)))).det =
      firstModeDensityConstant p n *
        ∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t := by
  let u : Fin p → ℝ := fun i => s i-t
  let V := (vandermonde u).det
  let W := (vandermonde fun i => Real.exp (4*s i)).det
  let M := ∏ i : Fin p, (u i)^n
  let E := ∏ i : Fin p, Real.exp (5*s i-Real.pi*Real.exp (4*s i))
  let C := (4:ℝ)^(∑ i : Fin p, i.val) * Real.pi^(p+∑ i : Fin p, i.val)
  let A := ∏ j : Fin p, (((n+j.val).factorial : ℝ)⁻¹)
  let F : ℝ := ((n+p).factorial : ℝ)
  let f (y : ℝ) := (∏ i : Fin p, (y-u i)) * (y^n * Real.exp (-y))
  have hF : F ≠ 0 := by dsimp [F]; positivity
  have H (y : ℝ) : todaTailDensity p n (s,y) t = (V*W*E*M/F) * f y := by
    have d : (vandermonde s).det = V := (Matrix.det_vandermonde_sub s t).symm
    have h (i : Fin p) : todaTailFactor n y (s i) t = (u i)^n*(y-u i) := by
      unfold todaTailFactor todaTailPower
      rw [max_eq_right (sub_nonneg.mpr (hs i))]
      dsimp [u]
      ring
    simp only [todaTailDensity, d, h, Finset.prod_mul_distrib]
    dsimp only [W,E,M,F,f]
    ring
  change _ = (C*A) * ∫ y in Ioi (0:ℝ), todaTailDensity p n (s,y) t
  rw [firstMode_weight_det u n, firstMode_auxiliary_det s]
  simp_rw [H]
  rw [integral_const_mul]
  change M*A*(correctedVandermonde u n).det * (C*(W*E)) =
    C*A*((V*W*E*M/F) * ∫ y in Ioi (0:ℝ), f y)
  have hc : (correctedVandermonde u n).det = V*(∫ y in Ioi (0:ℝ), f y)/F :=
    (eq_div_iff hF).2 (by simpa only [mul_comm (correctedVandermonde u n).det F] using
      correctedVandermonde_det_gamma_factor u n)
  rw [hc]
  ring

/-- Identification of the integrated, first-mode separated integrand
with the actual full §8 mass. -/
theorem firstMode_integral_eq_fullMass {p n : ℕ} (hn : 2 < n) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ici (fun _ : Fin p => t),
      (Matrix.of (fun i j : Fin p => tailMomentWeight (n+j.val) (s i-t))).det *
        (Matrix.of (fun i j : Fin p => auxiliarySummand 1 (s i) *
          (auxiliaryDerivativePolynomial j.val).eval (auxiliaryCoordinate 1 (s i)))).det) =
      firstModeDensityConstant p n * todaFullMass p n t := by
  rw [todaFullMass_eq_iterated hn ht, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ici fun s hs => firstMode_integrand_eq_density s t hs

#print axioms firstMode_integral_eq_fullMass
#print axioms firstMode_integrand_eq_density
#print axioms firstMode_weight_det
#print axioms firstMode_auxiliary_det
end Nuttall.LimitTwo
