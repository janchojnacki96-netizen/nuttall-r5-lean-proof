import Nuttall.ShiftCentralCircle
import Nuttall.ShiftCircleCoefficient
import Nuttall.ShiftAngularGaussianSharp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Nuttall

/-- The product of the two circle moduli, before symmetrization. -/
noncomputable def shiftScalarCircleModuli (M j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1+x)^(M-j) * Real.sqrt (1-x)^j

private theorem shiftScalarCircleModuli_exp {M j : ℕ} (hj : j ≤ M) {x : ℝ}
    (hx₀ : -1 < x) (hx₁ : x < 1) :
    shiftScalarCircleModuli M j x =
      Real.exp (((j:ℝ)/2)*Real.log (1-x^2)+((M:ℝ)/2-j)*Real.log (1+x)) := by
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  have hs (a : ℝ) (ha : 0 < a) : Real.sqrt a = Real.exp (Real.log a/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
    congr 1
    ring
  rw [shiftScalarCircleModuli, hs _ hp, hs _ hm,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hj]
  rw [show 1-x^2 = (1+x)*(1-x) by ring, Real.log_mul hp.ne' hm.ne']
  congr 1
  ring

/-- Symmetrization of the circle integrand gives the improved Gaussian
with coefficient M-2t-2t² used in the finite-rank norm table. -/
theorem shiftScalarCircleModuli_average_le {M j : ℕ} (hj : 2*j ≤ M) {x t : ℝ}
    (ht : (M:ℝ)/2-j ≤ t) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (shiftScalarCircleModuli M j x + shiftScalarCircleModuli M j (-x))/2 ≤
      Real.exp (-((M:ℝ)-2*t-2*t^2)*x^2/4) := by
  let S := {x : ℝ | (shiftScalarCircleModuli M j x + shiftScalarCircleModuli M j (-x))/2 ≤
      Real.exp (-((M:ℝ)-2*t-2*t^2)*x^2/4)}
  have hc : IsClosed S := by
    unfold S shiftScalarCircleModuli
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hinside : Set.Ioo (-1:ℝ) 1 ⊆ S := by
    intro y hy
    let β := (M:ℝ)/2-j
    let g := ((j:ℝ)/2)*Real.log (1-y^2)
    have hβ : 0 ≤ β := by
      have hj' : (2:ℝ)*j ≤ M := by exact_mod_cast hj
      dsimp [β]
      linarith
    have hjM : j ≤ M := by omega
    have hp : 0 < 1+y := by linarith [hy.1]
    have hm : 0 < 1-y := by linarith [hy.2]
    have hss : 0 < 1-y^2 := by rw [show 1-y^2 = (1+y)*(1-y) by ring]; positivity
    have hlogPos : Real.log (1+y) ≤ y := by
      have h := Real.log_le_sub_one_of_pos hp
      linarith only [h]
    have hlogNeg : Real.log (1-y) ≤ -y := by
      have h := Real.log_le_sub_one_of_pos hm
      linarith only [h]
    have hlog₀ : Real.log (1-y^2) ≤ -y^2 := by
      have h := Real.log_le_sub_one_of_pos hss
      linarith only [h]
    have hp' : shiftScalarCircleModuli M j y ≤ Real.exp (g+β*y) := by
      rw [shiftScalarCircleModuli_exp hjM hy.1 hy.2, Real.exp_le_exp]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogPos hβ)
    have hm' : shiftScalarCircleModuli M j (-y) ≤ Real.exp (g+β*(-y)) := by
      rw [shiftScalarCircleModuli_exp hjM (by linarith [hy.2]) (by linarith [hy.1]),
        neg_sq, show 1 + -y = 1-y by ring, Real.exp_le_exp]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogNeg hβ)
    have hg : g ≤ -((j:ℝ)/2)*y^2 := by
      have h := mul_le_mul_of_nonneg_left hlog₀ (by positivity : 0 ≤ (j:ℝ)/2)
      dsimp [g]
      linarith only [h]
    have ht' : β ≤ t := ht
    have hs : β^2 ≤ t^2 := pow_le_pow_left₀ hβ ht' _
    have hlast : g+(β*y)^2/2 ≤ -((M:ℝ)-2*t-2*t^2)*y^2/4 := by
      have h₁ := mul_le_mul_of_nonneg_right ht' (sq_nonneg y)
      have h₂ := mul_le_mul_of_nonneg_right hs (sq_nonneg y)
      dsimp [β] at h₁ h₂ ⊢
      nlinarith only [hg, h₁, h₂]
    change _ ≤ Real.exp (-((M:ℝ)-2*t-2*t^2)*y^2/4)
    calc
      _ ≤ (Real.exp (g+β*y)+Real.exp (g+β*(-y)))/2 :=
        div_le_div_of_nonneg_right (add_le_add hp' hm') (by norm_num)
      _ = Real.exp g*Real.cosh (β*y) := by
        rw [Real.cosh_eq, Real.exp_add, Real.exp_add, mul_neg]
        ring
      _ ≤ Real.exp g*Real.exp ((β*y)^2/2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; exact hlast
  apply hc.closure_subset_iff.mpr hinside
  rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
  exact ⟨hx₀,hx₁⟩

open Complex Polynomial MeasureTheory intervalIntegral
open scoped Polynomial Real

/-- The angular mean appearing in the parity-layer bound of §4.4. -/
noncomputable def shiftAngularGaussianMean (b : ℝ) : ℝ :=
  (1/(2*π))*(∫ θ in (0:ℝ)..2*π, Real.exp (-b*(Real.cos θ)^2))

/-- The angular Gaussian mean decreases as its parameter increases. -/
theorem shiftAngularGaussianMean_anti : Antitone shiftAngularGaussianMean := by
  intro a b hab
  unfold shiftAngularGaussianMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc (z : ℝ) : Continuous (fun θ : ℝ => Real.exp (-z*(Real.cos θ)^2)) := by fun_prop
  refine intervalIntegral.integral_mono_on (by positivity)
    ((hc b).intervalIntegrable _ _) ((hc a).intervalIntegrable _ _) (fun θ _ => ?_)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg _)

/-- The angular Gaussian mean bounds the central polynomial coefficient
without replacing the integral by an inverse-root envelope. -/
theorem norm_scalar_central_shift_coeff_le_gaussianMean {M j : ℕ}
    (hj : 2*j ≤ M) {t c d : ℝ} (ht : (M:ℝ)/2-j ≤ t)
    (hc : 0 < c) (hd : 0 < d) (hunit : c^2+d^2 = 1) (i : ℕ) :
    ‖(((C (c:ℂ)+C (d:ℂ)*X)^(M-j)) * (C (d:ℂ)-C (c:ℂ)*X)^j).coeff i‖ ≤
      shiftAngularGaussianMean (((M:ℝ)-2*t-2*t^2)*(c*d)^2) := by
  let P : ℂ[X] := (C (c:ℂ)+C (d:ℂ)*X)^(M-j) * (C (d:ℂ)-C (c:ℂ)*X)^j
  let a : ℝ := (M:ℝ)-2*t-2*t^2
  let b := a*(c*d)^2
  let F (θ : ℝ) := shiftScalarCircleModuli M j (2*c*d*Real.cos θ)
  let G (θ : ℝ) := Real.exp (-b*(Real.cos θ)^2)
  have hf : Continuous F := by unfold F shiftScalarCircleModuli; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have hfShift : Continuous (fun θ : ℝ => F (θ+π)) :=
    hf.comp (continuous_id.add continuous_const)
  have hperiod : Function.Periodic F (2*π) := by
    intro θ
    simp only [F, Real.cos_add_two_pi]
  have htrans :
      (∫ θ in (0:ℝ)..2*π, F (θ+π)) = ∫ θ in (0:ℝ)..2*π, F θ := by
    rw [integral_comp_add_right, zero_add, add_comm (2*π) π]
    simpa only [zero_add] using hperiod.intervalIntegral_add_eq π 0
  have heq :
      (∫ θ in (0:ℝ)..2*π, (F θ + F (θ+π))/2) = ∫ θ in (0:ℝ)..2*π, F θ := by
    rw [intervalIntegral.integral_div,
      integral_add (hf.intervalIntegrable _ _) (hfShift.intervalIntegrable _ _),
      htrans]
    ring
  have hFG (θ : ℝ) : (F θ+F (θ+π))/2 ≤ G θ := by
    have h₀ : 0 ≤ 2*c*d := by positivity
    have h₁ : 2*c*d ≤ 1 := by nlinarith only [hunit, sq_nonneg (c-d)]
    have hlow : -1 ≤ 2*c*d*Real.cos θ := by
      have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h₀
      linarith only [h, h₁]
    have hhigh : 2*c*d*Real.cos θ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) h₀
      linarith only [h, h₁]
    have h := shiftScalarCircleModuli_average_le hj ht hlow hhigh
    simp only [F, G, Real.cos_add_pi, mul_neg]
    convert h using 1
    congr 1
    dsimp only [b, a]
    ring
  have hInt : (∫ θ in (0:ℝ)..2*π, F θ) ≤ ∫ θ in (0:ℝ)..2*π, G θ := by
    rw [← heq]
    exact intervalIntegral.integral_mono_on (by positivity)
      (((hf.add hfShift).div_const 2).intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) (fun θ _ => hFG θ)
  have hmod (θ : ℝ) : ‖P.eval (Complex.exp ((θ:ℂ)*I))‖ = F θ := by
    obtain ⟨hpos, hneg⟩ := shiftCentral_factor_norm_sq hunit θ
    simp only [P, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, norm_mul, norm_pow,
      F, shiftScalarCircleModuli]
    rw [← hpos, ← hneg, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  change ‖P.coeff i‖ ≤ _
  calc
    _ ≤ Real.circleAverage (fun z => ‖P.eval z‖) 0 1 := norm_polynomialCoeff_le_circleAverage P i
    _ = (1/(2*π)) * ∫ θ in (0:ℝ)..2*π, F θ := by
      simp only [Real.circleAverage_def, one_div, smul_eq_mul, circleMap_zero, ofReal_one, one_mul, hmod]
    _ ≤ (1/(2*π)) * ∫ θ in (0:ℝ)..2*π, G θ :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = _ := rfl

/-- Transfer a normalized angular Gaussian estimate to a coefficient. -/
private theorem norm_scalar_central_shift_coeff_le_of_average {M j : ℕ}
    (hj : 2*j ≤ M) {t c d C₀ : ℝ} (ht : (M:ℝ)/2-j ≤ t)
    (hsize : 0 < (M:ℝ)-2*t-2*t^2) (hc : 0 < c) (hd : 0 < d)
    (hunit : c^2+d^2 = 1)
    (havg : let b := ((M:ℝ)-2*t-2*t^2)*(c*d)^2
      (1/(2*π))*(∫ θ in (0:ℝ)..2*π, Real.exp (-b*(Real.cos θ)^2)) ≤ C₀/Real.sqrt b)
    (i : ℕ) :
    ‖(((C (c:ℂ)+C (d:ℂ)*X)^(M-j)) * (C (d:ℂ)-C (c:ℂ)*X)^j).coeff i‖ ≤
      C₀/(c*d*Real.sqrt ((M:ℝ)-2*t-2*t^2)) := by
  have hroot : Real.sqrt (((M:ℝ)-2*t-2*t^2)*(c*d)^2) =
      Real.sqrt ((M:ℝ)-2*t-2*t^2)*(c*d) := by
    rw [Real.sqrt_mul hsize.le, Real.sqrt_sq (by positivity)]
  exact (norm_scalar_central_shift_coeff_le_gaussianMean hj ht hc hd hunit i).trans
    (havg.trans_eq (by rw [hroot, mul_comm (Real.sqrt ((M:ℝ)-2*t-2*t^2))]))

/-- The Gaussian bound with constant 0.887 for the scalar norm-table
coefficient. A positive layer size is required for this inverse-root bound. -/
theorem norm_scalar_central_shift_coeff_le {M j : ℕ} (hj : 2*j ≤ M) {t c d : ℝ}
    (ht : (M:ℝ)/2-j ≤ t) (hsize : 0 < (M:ℝ)-2*t-2*t^2)
    (hc : 0 < c) (hd : 0 < d) (hunit : c^2+d^2 = 1) (i : ℕ) :
    ‖(((C (c:ℂ)+C (d:ℂ)*X)^(M-j)) * (C (d:ℂ)-C (c:ℂ)*X)^j).coeff i‖ ≤
      (887/1000:ℝ)/(c*d*Real.sqrt ((M:ℝ)-2*t-2*t^2)) := by
  apply norm_scalar_central_shift_coeff_le_of_average hj ht hsize hc hd hunit _ i
  dsimp only
  have hb : 0 < ((M:ℝ)-2*t-2*t^2)*(c*d)^2 :=
    mul_pos hsize (sq_pos_of_pos (mul_pos hc hd))
  have hπ : Real.sqrt π ≤ (1774/1000:ℝ) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, Real.pi_lt_d6.le.trans (by norm_num)⟩
  apply (shiftAngularGaussian_average hb).trans
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by linarith only [hπ]) (by positivity)

/-- The stronger coefficient estimate for the Gaussian parameters at least 16. -/
theorem norm_scalar_central_shift_coeff_le_585 {M j : ℕ} (hj : 2*j ≤ M) {t c d : ℝ}
    (ht : (M:ℝ)/2-j ≤ t) (hsize : 0 < (M:ℝ)-2*t-2*t^2)
    (hc : 0 < c) (hd : 0 < d) (hunit : c^2+d^2 = 1)
    (hlarge : 16 ≤ ((M:ℝ)-2*t-2*t^2)*(c*d)^2) (i : ℕ) :
    ‖(((C (c:ℂ)+C (d:ℂ)*X)^(M-j)) * (C (d:ℂ)-C (c:ℂ)*X)^j).coeff i‖ ≤
      (585/1000:ℝ)/(c*d*Real.sqrt ((M:ℝ)-2*t-2*t^2)) :=
  norm_scalar_central_shift_coeff_le_of_average hj ht hsize hc hd hunit
    (shiftAngularGaussian_average_le_585 hlarge) i

#print axioms shiftScalarCircleModuli_average_le
#print axioms shiftAngularGaussianMean_anti
#print axioms norm_scalar_central_shift_coeff_le_gaussianMean
#print axioms norm_scalar_central_shift_coeff_le
#print axioms norm_scalar_central_shift_coeff_le_585

end Nuttall
