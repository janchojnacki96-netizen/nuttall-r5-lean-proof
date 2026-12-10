import Nuttall.LimitTwoMellinTailLine
import Nuttall.PsiSmoothness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The full theta series on the upward vertical line of Part I, §4. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set Filter LimitTwo
open scoped Topology

noncomputable section

/-- Index zero here corresponds to the first positive theta mode. -/
def dirichletTerm (n : ℕ) (z : ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-(1 + z) / 2)

def mellinZ (z : ℂ) : ℂ := ∑' n, dirichletTerm n z

private def majorant (c : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) ^ (-(1+c)/2)

private theorem norm_term (n : ℕ) (z : ℂ) :
    ‖dirichletTerm n z‖ = majorant z.re n := by
  unfold dirichletTerm majorant
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  congr 1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  simp

private theorem summable_majorant {c : ℝ} (hc : 1 < c) : Summable (majorant c) :=
  (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))

theorem summable_dirichletTerm {z : ℂ} (hz : 1 < z.re) :
    Summable (fun n => dirichletTerm n z) :=
  (summable_majorant hz).of_norm_bounded (fun n => (norm_term n z).le)

private theorem continuous_term (n : ℕ) : Continuous (dirichletTerm n) := by
  unfold dirichletTerm
  rw [show (fun z : ℂ => ((n+1 : ℕ) : ℂ) ^ (-(1+z)/2)) =
    (fun z : ℂ => Complex.exp (Complex.log ((n+1 : ℕ) : ℂ) * (-(1+z)/2))) by
      funext z; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)]]
  fun_prop

private theorem continuous_Z {σ : ℝ} (hσ : σ < -1) :
    Continuous (fun y => mellinZ (-mellinLinePoint σ y)) :=
  continuous_tsum (fun n => (continuous_term n).comp (continuous_mellinLinePoint σ).neg)
    (summable_majorant (c := -σ) (by linarith))
    (fun n y => by simp only [norm_term, Complex.neg_re, mellinLinePoint_re, le_refl])

private theorem bound_Z {σ : ℝ} (hσ : σ < -1) (y : ℝ) :
    ‖mellinZ (-mellinLinePoint σ y)‖ ≤ ∑' n, majorant (-σ) n := by
  have H (n : ℕ) : ‖dirichletTerm n (-mellinLinePoint σ y)‖ = majorant (-σ) n := by
    rw [norm_term, Complex.neg_re, mellinLinePoint_re]
  apply (norm_tsum_le_tsum_norm (by simpa only [H] using
    (summable_majorant (c := -σ) (by linarith)))).trans_eq
  simp only [H]

/-- Separate the positive integer from the Gamma factor, with the sign convention of §4. -/
theorem mellinModeFactor_split (n : ℕ) (z : ℂ) :
    mellinModeFactor (((n+1 : ℕ) : ℝ)^2 * Real.pi) z =
      mellinModeFactor Real.pi z * dirichletTerm n (-z) := by
  unfold mellinModeFactor dirichletTerm
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) Real.pi_pos.le,
    Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.natCast_cpow_natCast_mul (n+1) 2]
  push_cast
  rw [show (2 : ℂ)*((z-1)/4) = -(1 + -z)/2 by ring]
  ring

private def fullFactor (m : ℕ) (z : ℂ) : ℂ :=
  mellinIntegratedModeFactor Real.pi m z * mellinZ (-z)

private theorem continuous_full {σ : ℝ} (hσ : σ < -1) (m : ℕ) :
    Continuous (fun y => fullFactor m (mellinLinePoint σ y)) :=
  (continuous_mellinIntegratedModeFactor_on_line (by linarith) Real.pi_pos m).mul (continuous_Z hσ)

private theorem integrable_full {σ : ℝ} (hσ : σ < -1) (m k : ℕ) :
    Complex.VerticalIntegrable (fun z => z^k * fullFactor m z) σ := by
  unfold Complex.VerticalIntegrable
  simp only [fullFactor, ← mul_assoc]
  exact (mellinIntegratedModeFactor_vertical_pow_integrable (by linarith) Real.pi_pos m k).mul_bdd
    (continuous_Z hσ).aestronglyMeasurable (Eventually.of_forall (bound_Z hσ))

private theorem line_zero {σ : ℝ} (hσ : σ < -1) (t : ℝ) :
    mellinLineTimeIntegral σ (fullFactor 0) 0 t = (psi 0 t : ℂ) := by
  let L := mellinLinePoint σ
  let A (y : ℝ) := mellinModeFactor Real.pi (L y) * Complex.exp (L y * (t : ℂ))
  let F (n : ℕ) (y : ℝ) := A y * dirichletTerm n (-L y)
  have hE (y : ℝ) : ‖Complex.exp (L y * (t : ℂ))‖ = Real.exp (σ*t) := by
    simp [L, Complex.norm_exp, Complex.mul_re, mellinLinePoint_re]
  have hA : Integrable A :=
    (mellinModeFactor_verticalIntegrable Real.pi_pos (by linarith)).mul_bdd
      (((continuous_mellinLinePoint σ).mul continuous_const).cexp.aestronglyMeasurable) (Eventually.of_forall fun y => (hE y).le)
  have hN (n : ℕ) (y : ℝ) : ‖dirichletTerm n (-L y)‖ = majorant (-σ) n := by
    rw [norm_term, Complex.neg_re, mellinLinePoint_re]
  have hF (n : ℕ) : Integrable (F n) := hA.mul_bdd
    ((continuous_term n).comp (continuous_mellinLinePoint σ).neg).aestronglyMeasurable
    (Eventually.of_forall fun y => (hN n y).le)
  have hsum : Summable (fun n => ∫ y : ℝ, ‖F n y‖) := by
    simp only [F, norm_mul, hN, integral_mul_const]
    exact (summable_majorant (by linarith : 1 < -σ)).mul_left _
  let α : ℝ := 1/(2*Real.pi)
  have hmode (n : ℕ) : α • (∫ y : ℝ, F n y) = (W5.phiSummand (n+1) t : ℂ) := by
    have H := mellinLineTimeIntegral_phiSummand_deriv (Nat.succ_pos n) (by linarith : σ < 5) 0 t
    simp only [iteratedDeriv_zero] at H
    rw [← H]
    unfold mellinLineTimeIntegral
    simp only [pow_zero, one_mul, mellinModeFactor_split]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    dsimp [F, A, L]
    ring
  have hz (y : ℝ) : ∑' n, F n y = fullFactor 0 (L y) * Complex.exp (L y * (t : ℂ)) := by
    simp only [F, tsum_mul_left, fullFactor, mellinIntegratedModeFactor, pow_zero, one_mul]
    unfold A mellinZ
    ring
  change α • (∫ y : ℝ, (L y)^0 * fullFactor 0 (L y) * Complex.exp (L y * (t : ℂ))) = _
  simp only [pow_zero, one_mul, ← hz, ← integral_tsum_of_summable_integral_norm hF hsum,
    ← (hasSum_integral_of_summable_integral_norm hF hsum).summable.tsum_const_smul α, hmode]
  change (∑' n : ℕ, (W5.phiSummand (n+1) t : ℂ)) = (W5.Phi t : ℂ)
  rw [W5.Phi_eq_tsum_phiSummand, Complex.ofReal_tsum,
    (Complex.summable_ofReal.mpr (W5.phiSummand_summable t)).tsum_eq_zero_add]
  simp [W5.phiSummand_zero]

private theorem line_psi {σ : ℝ} (hσ : σ < -1) (m : ℕ) (t : ℝ) :
    mellinLineTimeIntegral σ (fullFactor m) 0 t = (psi m t : ℂ) := by
  induction m generalizing t with
  | zero => exact line_zero hσ t
  | succ m ih =>
    have H : fullFactor (m+1) = fun z => -z⁻¹ * fullFactor m z := by
      funext z
      simp only [fullFactor, mellinIntegratedModeFactor, pow_succ]
      ring
    rw [H, ← mellinLineTimeIntegral_tail (by linarith) (continuous_full hσ m)
      (by simpa only [pow_zero,one_mul] using integrable_full hσ m 0) (integrable_full hσ m 1)]
    simp only [ih, integral_complex_ofReal, psi, tailIntegral, integral_Ici_eq_integral_Ioi]

/-- The exact transform on the manuscript's right half-plane after m upper-tail integrals. -/
def mellinWeight (m : ℕ) (z : ℂ) : ℂ :=
  (z-1)/8 * Complex.Gamma ((z+5)/4) * (Real.pi : ℂ)^(-(z+1)/4) * mellinZ z * (z⁻¹)^m

private theorem reflected_fullFactor (m : ℕ) (z : ℂ) : fullFactor m (-z) = mellinWeight m z := by
  simp only [fullFactor, mellinIntegratedModeFactor, mellinModeFactor, neg_inv, neg_neg,
    sub_neg_eq_add, mellinWeight]
  rw [show (5 : ℂ) + z = z + 5 by ring, show (-z-1)/4 = -(z+1)/4 by ring]
  ring

/-- On every upward line c>1, all ordinary time derivatives of the physical full kernel.
The factor −z for each derivative and z⁻¹ for each tail integration are explicit. -/
theorem iteratedDeriv_psi_eq_mellinWeight {c : ℝ} (hc : 1 < c) (m j : ℕ) (t : ℝ) :
    Complex.ofReal (iteratedDeriv j (psi m) t) =
      (1/(2*Real.pi) : ℝ) • ∫ y : ℝ, let z := mellinLinePoint c y
        (-z)^j * mellinWeight m z * Complex.exp (-z * (t : ℂ)) := by
  have hσ : -c < -1 := by linarith
  have H (k : ℕ) (x : ℝ) : mellinLineTimeIntegral (-c) (fullFactor m) k x =
      Complex.ofReal (iteratedDeriv k (psi m) x) := by
    induction k generalizing x with
    | zero => simpa only [iteratedDeriv_zero] using line_psi hσ m x
    | succ k ih =>
      have hd := mellinLineTimeIntegral_hasDerivAt_succ (continuous_full hσ m)
        (integrable_full hσ m k) (integrable_full hσ m (k+1)) x
      rw [funext ih] at hd
      have hp := (ContDiff.differentiable_iteratedDeriv k (contDiff_psi m)
        (mod_cast ENat.natCast_lt_top k)).differentiableAt (x := x)
      rw [← hd.deriv, iteratedDeriv_succ, hp.hasDerivAt.ofReal_comp.deriv]
  rw [← H]
  unfold mellinLineTimeIntegral
  congr 1
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with y
  simp only [show mellinLinePoint (-c) (-y) = -mellinLinePoint c y by
    simp [mellinLinePoint]; ring, reflected_fullFactor]

end
end Nuttall.DeficitI

