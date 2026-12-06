import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Nuttall.LimitTwoGammaInverseMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! Explicit bounds on the signed part of a gamma polynomial below the cut-off. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Polynomial
open scoped BigOperators

noncomputable def polyGammaSmall (B : ℝ) (P : Polynomial ℝ) (n : ℕ) : ℝ :=
  ∫ y in Ioc 0 B, y^n * P.eval y * Real.exp (-y)

theorem polyGammaIntegral_split (P : Polynomial ℝ) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    polyGammaIntegral 0 P n = polyGammaSmall B P n + polyGammaIntegral B P n := by
  unfold polyGammaIntegral polyGammaSmall
  rw [← Ioc_union_Ioi_eq_Ioi hB, setIntegral_union]
  · exact disjoint_left.2 fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
  · exact measurableSet_Ioi
  · exact (polyGamma_integrable P n (B := 0) le_rfl).mono_set Ioc_subset_Ioi_self
  · exact polyGamma_integrable P n hB

/-- On 0<Y≤B each |Y−vᵢ|≤B and exp(−Y)≤1. -/
theorem abs_polyGammaSmall_le {p : ℕ} (v : Fin p → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hv0 : ∀ i, 0 ≤ v i) (hvB : ∀ i, v i ≤ B) (n : ℕ) :
    |polyGammaSmall B (nodePolynomial v) n| ≤ B^(n+p+1)/(n+1 : ℝ) := by
  let f (y : ℝ) := y^n * (nodePolynomial v).eval y * Real.exp (-y)
  have hfi : IntegrableOn f (Ioc 0 B) :=
    (polyGamma_integrable (nodePolynomial v) n (B := 0) le_rfl).mono_set Ioc_subset_Ioi_self
  have hm : IntegrableOn (fun y : ℝ => B^p * y^n) (Ioc 0 B) :=
    ((continuous_pow n).intervalIntegrable 0 B).1.const_mul _
  calc
    _ ≤ ∫ y in Ioc 0 B, |f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Ioc 0 B, B^p*y^n := by
      apply setIntegral_mono_on hfi.abs hm measurableSet_Ioc
      intro y hy
      have hy0 : 0 ≤ y := hy.1.le
      have hY : Real.exp (-y) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have HP : |(nodePolynomial v).eval y| ≤ B^p := by
        rw [nodePolynomial_eval, Finset.abs_prod]
        have HH : (∏ i : Fin p, |y-v i|) ≤ ∏ _i : Fin p, B :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
            abs_le.mpr ⟨by linarith [hvB i], by linarith [hv0 i, hy.2]⟩)
        simpa using HH
      simp only [f, abs_mul, abs_of_nonneg (pow_nonneg hy0 _), abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ y^n * |(nodePolynomial v).eval y| * 1 :=
          mul_le_mul_of_nonneg_left hY (mul_nonneg (pow_nonneg hy0 _) (abs_nonneg _))
        _ ≤ _ := by
          rw [mul_one, mul_comm (B^p)]
          exact mul_le_mul_of_nonneg_left HP (pow_nonneg hy0 _)
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hB, integral_pow]
      rw [zero_pow (by omega : n+1 ≠ 0), sub_zero, show n+p+1 = p+(n+1) by omega, pow_add]
      ring

/-- The factor left by the last node is exactly linear in that node.
Both terms use the same moment normalization. -/
theorem polyGammaIntegral_snoc_affine {p : ℕ} (v : Fin p → ℝ) (u : ℝ)
    {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    polyGammaIntegral B (nodePolynomial (Fin.snoc v u)) n =
      polyGammaIntegral B (nodePolynomial v) (n+1) -
      u * polyGammaIntegral B (nodePolynomial v) n := by
  unfold polyGammaIntegral
  rw [← integral_const_mul, ← integral_sub (polyGamma_integrable _ _ hB)
    ((polyGamma_integrable (nodePolynomial v) n hB).const_mul u)]
  congr 1
  funext y
  simp only [nodePolynomial_eval, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, pow_succ]
  ring

/-- Transfer the truncated ratio through bounded signed errors.
To instantiate the hypothesis on H, compare its small part to H⁺. -/
theorem gammaInverseMoment_ratio_with_errors {L A H Apos Hpos Aerr Herr : ℝ}
    (hL : 0 < L) (hAp : 0 < Apos) (hHp : 0 < Hpos)
    (hA : A = Apos + Aerr) (hH : H = Hpos + Herr)
    (hmain : L*Hpos ≤ Apos)
    (hAe : |Aerr| ≤ Apos/2) (hHe : |Herr| ≤ Hpos/2) :
    0 < A ∧ 0 < H ∧ H/A ≤ 3/L := by
  obtain ⟨hae₁,hae₂⟩ := abs_le.mp hAe
  obtain ⟨hhe₁,hhe₂⟩ := abs_le.mp hHe
  have ha : 0 < A := by linarith
  have hh : 0 < H := by linarith
  refine ⟨ha, hh, (div_le_div_iff₀ ha hL).mpr ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (show H ≤ (3/2)*Hpos by linarith) hL.le
  have h₂ := mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ) ≤ 3/2)
  nlinarith only [h₁, h₂, hA, hae₁]

#print axioms polyGammaIntegral_split
#print axioms abs_polyGammaSmall_le
#print axioms polyGammaIntegral_snoc_affine
#print axioms gammaInverseMoment_ratio_with_errors
end Nuttall.LimitTwo
