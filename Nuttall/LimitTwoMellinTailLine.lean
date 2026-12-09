import Nuttall.LimitTwoMellinOrdinaryDerivative
import Nuttall.TailIteration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact upper-tail multiplier on a fixed line σ<0. This proof
uses exponential decay in physical time and the improper fundamental
theorem, rather than an unverified exchange of two improper integrals. -/
namespace Nuttall.LimitTwo
open Complex Set MeasureTheory Filter
open scoped Topology

theorem linePoint_ne_zero {σ : ℝ} (hσ : σ < 0) (y : ℝ) :
    mellinLinePoint σ y ≠ 0 := by
  intro h
  have E := congrArg Complex.re h
  rw [mellinLinePoint_re,Complex.zero_re] at E
  exact hσ.ne E

private theorem norm_inv_linePoint_le {σ : ℝ} (hσ : σ < 0) (y : ℝ) :
    ‖(mellinLinePoint σ y)⁻¹‖ ≤ |σ|⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr hσ.ne)
    (by simpa only [mellinLinePoint_re] using Complex.abs_re_le_norm (mellinLinePoint σ y))

private theorem continuous_inv_linePoint {σ : ℝ} (hσ : σ < 0) :
    Continuous (fun y => (mellinLinePoint σ y)⁻¹) :=
  (continuous_mellinLinePoint σ).inv₀ (linePoint_ne_zero hσ)

private theorem integrable_inverse_mul_on_line {σ : ℝ} {A : ℂ → ℂ}
    (hσ : σ < 0) (hc : Continuous (fun y => A (mellinLinePoint σ y)))
    (hA : Complex.VerticalIntegrable A σ) :
    Complex.VerticalIntegrable (fun z => -z⁻¹*A z) σ := by
  have hm := ((continuous_inv_linePoint hσ).neg.mul hc).aestronglyMeasurable (μ := volume)
  exact (hA.norm.const_mul |σ|⁻¹).mono' hm (Eventually.of_forall fun y => by
    change ‖-(mellinLinePoint σ y)⁻¹*A (mellinLinePoint σ y)‖ ≤ _
    rw [norm_mul,norm_neg]
    exact mul_le_mul_of_nonneg_right (norm_inv_linePoint_le hσ y) (norm_nonneg _))

private theorem norm_mellinLineTimeIntegral_zero_le (A : ℂ → ℂ) (σ t : ℝ) :
    ‖mellinLineTimeIntegral σ A 0 t‖ ≤
      ((1/(2*Real.pi))*(∫ y : ℝ, ‖A (mellinLinePoint σ y)‖))*Real.exp (σ*t) := by
  unfold mellinLineTimeIntegral
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := norm_integral_le_integral_norm (μ := volume)
    (f := fun y : ℝ => A (mellinLinePoint σ y)*Complex.exp (mellinLinePoint σ y*(t:ℂ)))
  simp only [pow_zero,one_mul]
  have h' : (∫ y : ℝ, ‖A (mellinLinePoint σ y)*Complex.exp (mellinLinePoint σ y*(t:ℂ))‖) =
      (∫ y : ℝ, ‖A (mellinLinePoint σ y)‖)*Real.exp (σ*t) := by
    simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mellinLinePoint_re,integral_mul_const]
  rw [h'] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

/-- One upper-tail integration multiplies the true Mellin factor by
−1/z. Both boundary terms and absolute convergence are tracked. -/
theorem mellinLineTimeIntegral_tail {σ : ℝ} {A : ℂ → ℂ}
    (hσ : σ < 0) (hc : Continuous (fun y => A (mellinLinePoint σ y)))
    (hA : Complex.VerticalIntegrable A σ)
    (hA1 : Complex.VerticalIntegrable (fun z => z^1*A z) σ) (t : ℝ) :
    (∫ x in Ioi t, mellinLineTimeIntegral σ A 0 x) =
      mellinLineTimeIntegral σ (fun z => -z⁻¹*A z) 0 t := by
  let B (z : ℂ) := -z⁻¹*A z
  let F := mellinLineTimeIntegral σ A 0
  let G := mellinLineTimeIntegral σ B 0
  have hSc (y : ℝ) : (mellinLinePoint σ y)^1*B (mellinLinePoint σ y) =
      -A (mellinLinePoint σ y) := by
    unfold B
    rw [pow_one,← mul_assoc,mul_neg,mul_inv_cancel₀ (linePoint_ne_zero hσ y),neg_one_mul]
  have hGc : Continuous (fun y => B (mellinLinePoint σ y)) :=
    (continuous_inv_linePoint hσ).neg.mul hc
  have hB : Complex.VerticalIntegrable B σ := integrable_inverse_mul_on_line hσ hc hA
  have h1B : Complex.VerticalIntegrable (fun z => z^1*B z) σ := by
    exact hA.neg.congr (Eventually.of_forall fun y => (hSc y).symm)
  have hD (x : ℝ) : HasDerivAt G (-F x) x := by
    convert mellinLineTimeIntegral_hasDerivAt_succ hGc
      (by simpa only [pow_zero,one_mul] using hB) h1B x using 1
    unfold F mellinLineTimeIntegral
    simp only [pow_zero,one_mul,hSc,neg_mul,integral_neg,smul_neg]
  have hF (x : ℝ) : HasDerivAt F (mellinLineTimeIntegral σ A 1 x) x := by
    exact mellinLineTimeIntegral_hasDerivAt_succ hc
      (by simpa only [pow_zero,one_mul] using hA) hA1 x
  let C (a : ℂ → ℂ) : ℝ := (1/(2*Real.pi))*(∫ y : ℝ, ‖a (mellinLinePoint σ y)‖)
  have hInt : IntegrableOn F (Ioi t) :=
    ((integrableOn_exp_mul_Ioi hσ t).const_mul (C A)).mono'
      ((continuous_iff_continuousAt.mpr (fun x => (hF x).continuousAt)).aestronglyMeasurable)
      (Eventually.of_forall fun x => norm_mellinLineTimeIntegral_zero_le A σ x)
  have hE : Tendsto (fun x : ℝ => Real.exp (σ*x)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [pow_one] using (tendsto_neg_const_mul_pow_atTop (n := 1) (by decide) hσ)
  have hG : Tendsto G atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun x => norm_mellinLineTimeIntegral_zero_le B σ x)
      (by simpa only [mul_zero] using hE.const_mul (C B))
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t)
    (fun x _ => hD x) hInt.neg hG
  rw [integral_neg,zero_sub,neg_inj] at H
  exact H

/-- The Mellin factor of the actual individual mode after m tail
integrations. The formula is used only on nonzero points of fixed
lines with negative real part. -/
noncomputable def mellinIntegratedModeFactor (Z : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (-z⁻¹)^m*mellinModeFactor Z z

theorem continuous_mellinIntegratedModeFactor_on_line {σ Z : ℝ} (hσ : σ < 0)
    (hZ : 0 < Z) (m : ℕ) :
    Continuous (fun y => mellinIntegratedModeFactor Z m (mellinLinePoint σ y)) :=
  ((continuous_inv_linePoint hσ).neg.pow m).mul
    (continuous_mellinModeFactor_on_line hZ (by linarith))

theorem mellinIntegratedModeFactor_vertical_pow_integrable {σ Z : ℝ} (hσ : σ < 0)
    (hZ : 0 < Z) (m k : ℕ) :
    Complex.VerticalIntegrable (fun z => z^k*mellinIntegratedModeFactor Z m z) σ := by
  have H := mellinModeFactor_vertical_pow_integrable hZ (by linarith : σ < 5) k
  have hC := (continuous_mellinLinePoint σ).pow k |>.mul
    (continuous_mellinIntegratedModeFactor_on_line hσ hZ m)
  refine (H.norm.const_mul (|σ|⁻¹^m)).mono' hC.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  let z := mellinLinePoint σ y
  change ‖z^k*((-z⁻¹)^m*mellinModeFactor Z z)‖ ≤ |σ|⁻¹^m*‖z^k*mellinModeFactor Z z‖
  rw [show z^k*((-z⁻¹)^m*mellinModeFactor Z z) = (-z⁻¹)^m*(z^k*mellinModeFactor Z z) by ring,
    norm_mul,norm_pow,norm_neg]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (norm_inv_linePoint_le hσ y) m) (norm_nonneg _)

/-- Exactly the real tail iterate of the individual theta mode,
not a surrogate density; no restriction on physical t is needed. -/
theorem mellinLineTimeIntegral_phiSummand_tailIterate {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hσ : σ < 0) (m : ℕ) (t : ℝ) :
    mellinLineTimeIntegral σ (mellinIntegratedModeFactor ((n:ℝ)^2*Real.pi) m) 0 t =
      (tailIterate (W5.phiSummand n) m t:ℂ) := by
  let Z : ℝ := (n:ℝ)^2*Real.pi
  have hZ : 0 < Z := by unfold Z; positivity
  induction m generalizing t with
  | zero =>
    have E : mellinIntegratedModeFactor Z 0=mellinModeFactor Z :=
      funext fun _ => by simp [mellinIntegratedModeFactor]
    rw [E]
    simpa only [iteratedDeriv_zero,tailIterate] using
      mellinLineTimeIntegral_phiSummand_deriv hn (show σ < 5 by linarith) 0 t
  | succ m ih =>
    have E : mellinIntegratedModeFactor Z (m+1) =
        fun z => -z⁻¹*mellinIntegratedModeFactor Z m z := by
      funext z
      unfold mellinIntegratedModeFactor
      rw [pow_succ]
      ring
    rw [E,← mellinLineTimeIntegral_tail hσ
      (continuous_mellinIntegratedModeFactor_on_line hσ hZ m)
      (by simpa only [pow_zero,one_mul] using
        mellinIntegratedModeFactor_vertical_pow_integrable hσ hZ m 0)
      (mellinIntegratedModeFactor_vertical_pow_integrable hσ hZ m 1)]
    calc
      _ = ∫ x in Ioi t, (tailIterate (W5.phiSummand n) m x:ℂ) :=
        integral_congr_ae (Eventually.of_forall fun x => ih x)
      _ = _ := by
        rw [integral_complex_ofReal]
        simp only [tailIterate,tailIntegral,integral_Ici_eq_integral_Ioi]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinLineTimeIntegral_tail
#print axioms Nuttall.LimitTwo.mellinLineTimeIntegral_phiSummand_tailIterate
