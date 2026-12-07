import Nuttall.LimitTwoMellinGamma
import Mathlib.Analysis.MellinInversion
import W5.Statement

/-! Exact single-component Mellin transform in §11, with convergence. -/

namespace Nuttall.LimitTwo

open Complex MeasureTheory Set

noncomputable section

def mellinModeShape (x : ℝ) : ℂ :=
  (x : ℂ) * (2 * (x : ℂ) - 3) * (Real.exp (-x) : ℂ)

def mellinModeArgument (Z : ℝ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (-1 : ℂ) • mellinModeShape (Z * Real.rpow x (-4))

def mellinModeFactor (Z : ℝ) (z : ℂ) : ℂ :=
  -(1 + z) / 8 * Complex.Gamma ((5 - z) / 4) * (Z : ℂ) ^ ((z - 1) / 4)

private theorem mode_weight_eq (v : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (v - 1) • mellinModeShape x =
      (Real.exp (-x) : ℂ) * (x : ℂ) ^ ((v + 1) - 1) * (2 * (x : ℂ) - 3) := by
  rw [show v + 1 - 1 = (v - 1) + 1 by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
  simp only [mellinModeShape, smul_eq_mul]
  ring

private theorem mode_weight_split (v : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (v - 1) • mellinModeShape x =
      2 * ((Real.exp (-x) : ℂ) * (x : ℂ) ^ ((v + 2) - 1)) -
      3 * ((Real.exp (-x) : ℂ) * (x : ℂ) ^ ((v + 1) - 1)) := by
  rw [mode_weight_eq v hx, show v + 2 - 1 = (v + 1 - 1) + 1 by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
  ring

private theorem shape_convergent {v : ℂ} (hv : 0 < (v + 1).re) :
    MellinConvergent mellinModeShape v := by
  have hv' : 0 < (v + 2).re := by
    have h := hv
    simp at h ⊢
    linarith
  unfold MellinConvergent
  exact (integrableOn_congr_fun (fun x hx => mode_weight_split v hx)
    measurableSet_Ioi).mpr
    (((Complex.GammaIntegral_convergent hv').const_mul 2).sub
      ((Complex.GammaIntegral_convergent hv).const_mul 3))

private theorem mode_parameter (z : ℂ) : (z - 1) / ((-4 : ℝ) : ℂ) + 1 = (5 - z) / 4 := by
  push_cast
  ring

private theorem mode_parameter_pos {z : ℂ} (hz : z.re < 5) : 0 < ((5 - z) / 4).re := by
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.sub_re]
  norm_num
  exact hz

theorem mellinModeArgument_convergent {Z : ℝ} (hZ : 0 < Z) {z : ℂ} (hz : z.re < 5) :
    MellinConvergent (mellinModeArgument Z) z := by
  unfold mellinModeArgument
  rw [MellinConvergent.cpow_smul, ← sub_eq_add_neg]
  change MellinConvergent (fun x : ℝ => (fun y : ℝ => mellinModeShape (Z * y)) (x ^ (-4 : ℝ))) _
  rw [MellinConvergent.comp_rpow (f := fun y : ℝ => mellinModeShape (Z * y)) (s := z - 1) (by norm_num : (-4 : ℝ) ≠ 0),
    MellinConvergent.comp_mul_left (f := mellinModeShape) hZ]
  apply shape_convergent
  rw [mode_parameter]
  exact mode_parameter_pos hz

theorem mellinModeArgument_eq {Z : ℝ} (hZ : 0 < Z) {z : ℂ} (hz : z.re < 5) :
    mellin (mellinModeArgument Z) z = mellinModeFactor Z z := by
  unfold mellinModeArgument
  rw [mellin_cpow_smul, ← sub_eq_add_neg]
  change mellin (fun x : ℝ => (fun y : ℝ => mellinModeShape (Z * y)) (x ^ (-4 : ℝ))) _ = _
  rw [mellin_comp_rpow (fun y : ℝ => mellinModeShape (Z * y)) (z - 1) (-4), mellin_comp_mul_left mellinModeShape _ hZ]
  have hshape :
      mellin mellinModeShape ((z - 1) / ((-4 : ℝ) : ℂ)) =
        ∫ x : ℝ in Ioi 0, (Real.exp (-x) : ℂ) *
          (x : ℂ) ^ (((5 - z) / 4) - 1) * (2 * (x : ℂ) - 3) := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [mode_weight_eq _ hx, mode_parameter]
  have hpow : -((z - 1) / ((-4 : ℝ) : ℂ)) = (z - 1) / 4 := by
    push_cast
    ring
  rw [hshape, hpow]
  rw [← Complex.coe_smul, smul_eq_mul,
    show (((|(-4 : ℝ)|⁻¹ : ℝ) : ℂ)) = (4 : ℂ)⁻¹ by norm_num,
    mul_comm ((4 : ℂ)⁻¹), ← div_eq_mul_inv]
  exact mellin_mode_gamma_integral hz Z

private theorem phi_mode_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (W5.phiSummand n (-Real.log x) : ℂ) =
      mellinModeArgument ((n : ℝ)^2 * Real.pi) x := by
  have h₄ : Real.exp (4 * -Real.log x) = Real.rpow x (-4) := by
    change _ = x ^ (-4 : ℝ)
    rw [Real.rpow_def_of_pos hx]
    congr 1; ring
  have h₁ : Real.exp (-Real.log x) = x⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hx]
  have h₅ : Real.exp (5 * -Real.log x) = Real.exp (-Real.log x) *
      Real.exp (4 * -Real.log x) := by rw [← Real.exp_add]; congr 1; ring
  have h₉ : Real.exp (9 * -Real.log x) = Real.exp (-Real.log x) *
      Real.exp (4 * -Real.log x) ^ 2 := by rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold W5.phiSummand mellinModeArgument mellinModeShape
  rw [h₉, h₅, h₁, h₄]
  simp only [Complex.cpow_neg, Complex.cpow_one, smul_eq_mul]
  push_cast
  ring

theorem mellin_phiSummand_negLog {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z.re < 5) :
    mellin (fun x : ℝ => (W5.phiSummand n (-Real.log x) : ℂ)) z =
      mellinModeFactor ((n : ℝ)^2 * Real.pi) z := by
  rw [← mellinModeArgument_eq (by positivity) hz]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [phi_mode_eq n hx]

theorem mellinConvergent_phiSummand_negLog {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z.re < 5) :
    MellinConvergent (fun x : ℝ => (W5.phiSummand n (-Real.log x) : ℂ)) z := by
  unfold MellinConvergent
  apply (integrableOn_congr_fun (g := fun x : ℝ =>
    (x : ℂ) ^ (z - 1) • mellinModeArgument ((n : ℝ)^2 * Real.pi) x)
    ?_ measurableSet_Ioi).mpr (mellinModeArgument_convergent (by positivity) hz)
  intro x hx
  dsimp only
  rw [phi_mode_eq n hx]

/-- Inversion on a fixed vertical line, once its absolute integrability is provided. -/
theorem mellinInv_phiSummand_negLog_of_vertical {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hσ : σ < 5) (t : ℝ)
    (hVert : Complex.VerticalIntegrable (mellinModeFactor ((n : ℝ)^2 * Real.pi)) σ) :
    mellinInv σ (mellinModeFactor ((n : ℝ)^2 * Real.pi)) (Real.exp (-t)) =
      (W5.phiSummand n t : ℂ) := by
  let f := fun x : ℝ => (W5.phiSummand n (-Real.log x) : ℂ)
  have heq (y : ℝ) : mellin f ((σ : ℂ) + (y : ℂ) * I) =
      mellinModeFactor ((n : ℝ)^2 * Real.pi) ((σ : ℂ) + (y : ℂ) * I) :=
    mellin_phiSummand_negLog hn (by simpa using hσ)
  have heq' : Complex.VerticalIntegrable (mellin f) σ := by
    unfold Complex.VerticalIntegrable at *
    exact hVert.congr (Filter.Eventually.of_forall fun y => (heq y).symm)
  have hc : ContinuousAt f (Real.exp (-t)) := by
    have hl := Real.continuousAt_log (x := Real.exp (-t)) (Real.exp_ne_zero _)
    unfold f W5.phiSummand
    fun_prop
  calc
    mellinInv σ (mellinModeFactor ((n : ℝ)^2 * Real.pi)) (Real.exp (-t)) =
        mellinInv σ (mellin f) (Real.exp (-t)) := by simp only [mellinInv, heq]
    _ = f (Real.exp (-t)) :=
      mellinInv_mellin_eq σ f (Real.exp_pos _)
        (mellinConvergent_phiSummand_negLog hn (by simpa using hσ)) heq' hc
    _ = (W5.phiSummand n t : ℂ) := by simp [f]

end

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellin_phiSummand_negLog
#print axioms Nuttall.LimitTwo.mellinConvergent_phiSummand_negLog
#print axioms Nuttall.LimitTwo.mellinInv_phiSummand_negLog_of_vertical
