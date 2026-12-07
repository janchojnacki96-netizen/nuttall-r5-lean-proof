import Nuttall.LimitTwoTodaFirstIntegrand
import Nuttall.AuxiliarySeries
import Nuttall.Literature.Andreief

/-! The separated first-mode moment determinant equals the full §8
mass with its exact positive prefactor. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Matrix
open scoped BigOperators

noncomputable def firstModeSignedAuxJet (j : ℕ) (s : ℝ) : ℝ :=
  auxiliaryWeightedSummand (auxiliaryDerivativePolynomial j) 1 s

private theorem firstMode_power_pair_integrable (k j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => (s-t)^k * firstModeSignedAuxJet j s) (Ici t) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s ≥ 0, ‖firstModeSignedAuxJet j s‖ ≤ C * Real.exp (-s) := by
    exact ⟨_, fun s hs => auxiliaryWeightedSummand_le_exponential
      (auxiliaryDerivativePolynomial j) 1 hs⟩
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
  have hi := (polynomial_exp_integrable k ht).const_mul C
  have hcont : Continuous (fun s => (s-t)^k * firstModeSignedAuxJet j s) := by
    apply Continuous.mul (by fun_prop)
    exact (show Differentiable ℝ (firstModeSignedAuxJet j) from fun s =>
      (auxiliary_polynomial_summand_hasDerivAt j 1 s).differentiableAt).continuous
  refine hi.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hs0 : 0 ≤ s := ht.trans hs
  rw [norm_mul, Real.norm_eq_abs ((s-t)^k), abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hs) _)]
  calc
    _ ≤ (s-t)^k*(C*Real.exp (-s)) :=
      mul_le_mul_of_nonneg_left (hC s hs0) (pow_nonneg (sub_nonneg.mpr hs) _)
    _ ≤ s^k*(C*Real.exp (-s)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs) (sub_le_self _ ht) _)
        (mul_nonneg hc (Real.exp_nonneg _))
    _ ≤ s^k*(C*Real.exp (-(1/2:ℝ)*s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) hc) (pow_nonneg hs0 _)
    _ = _ := by ring

theorem firstMode_weight_pair_integrable (k j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s => tailMomentWeight k (s-t) * firstModeSignedAuxJet j s) (Ici t) := by
  have E : (fun s => tailMomentWeight k (s-t) * firstModeSignedAuxJet j s) =
      (fun s => (s-t)^k*firstModeSignedAuxJet j s/(k.factorial:ℝ)) -
      (fun s => (s-t)^(k+1)*firstModeSignedAuxJet j s/((k+1).factorial:ℝ)) := by
    funext s
    simp only [tailMomentWeight, Pi.sub_apply, sub_mul, div_mul_eq_mul_div]
  rw [E]
  exact ((firstMode_power_pair_integrable k j ht).div_const _).sub
    ((firstMode_power_pair_integrable (k+1) j ht).div_const _)

/-- The only literature assumption is Andréief itself; its paired
integrability hypotheses are proved for the actual first mode. -/
theorem firstMode_moment_det_eq_fullMass {p n : ℕ} (hn : 2 < n) {t : ℝ} (ht : 0 ≤ t) :
    (p.factorial:ℝ) *
      (Matrix.of (fun i j : Fin p => ∫ s in Ici t,
        tailMomentWeight (n+i.val) (s-t) * firstModeSignedAuxJet j.val s)).det =
      firstModeDensityConstant p n * todaFullMass p n t := by
  let μ := (volume : Measure ℝ).restrict (Ici t)
  rw [Literature.andreief μ (fun i s => tailMomentWeight (n+i.val) (s-t))
    (fun j => firstModeSignedAuxJet j.val) (fun i j => firstMode_weight_pair_integrable _ _ ht)]
  have E : (Measure.pi (fun _ : Fin p => μ)) = volume.restrict (Ici (fun _ : Fin p => t)) := by
    dsimp [μ]
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin p => (volume : Measure ℝ))]
    congr 1
    ext s
    simp [Pi.le_def]
  rw [E, ← firstMode_integral_eq_fullMass hn ht]
  apply setIntegral_congr_fun measurableSet_Ici
  intro s _
  have H₁ : (Matrix.of (fun i j : Fin p => tailMomentWeight (n+i.val) (s j-t))).det =
      (Matrix.of (fun i j : Fin p => tailMomentWeight (n+j.val) (s i-t))).det :=
    Matrix.det_transpose _
  have H₂ : (Matrix.of (fun i j : Fin p => firstModeSignedAuxJet i.val (s j))).det =
      (Matrix.of (fun i j : Fin p => auxiliarySummand 1 (s i) *
        (auxiliaryDerivativePolynomial j.val).eval (auxiliaryCoordinate 1 (s i)))).det :=
    Matrix.det_transpose _
  exact congrArg₂ (· * ·) H₁ H₂

#print axioms firstMode_weight_pair_integrable
#print axioms firstMode_moment_det_eq_fullMass
end Nuttall.LimitTwo
