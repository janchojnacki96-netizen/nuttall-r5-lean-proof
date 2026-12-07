import Nuttall.LimitTwoMellinMode
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Absolute inversion of the actual individual theta component on fixed lines. -/

namespace Nuttall.LimitTwo

open Complex MeasureTheory

private theorem mode_line_parts (σ y : ℝ) :
    (((5 - ((σ : ℂ) + (y : ℂ) * I)) / 4 : ℂ).re = (5 - σ) / 4) ∧
    (((5 - ((σ : ℂ) + (y : ℂ) * I)) / 4 : ℂ).im = -y / 4) := by
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
  simp

theorem mellinModeFactor_verticalIntegrable {Z σ : ℝ} (hZ : 0 < Z) (hσ : σ < 5) :
    Complex.VerticalIntegrable (mellinModeFactor Z) σ := by
  let α : ℝ := (5 - σ) / 4
  let G : ℝ := Real.Gamma α
  let H : ℝ := Real.Gamma (α + 3)
  let K : ℝ := Real.rpow Z ((σ - 1) / 4)
  let L : ℝ := |1 + σ| + 1
  let C : ℝ := 2 * L * (G + 64 * H) * K / 8
  have hα : 0 < α := by dsimp [α]; linarith
  have hG : 0 ≤ G := (Real.Gamma_pos_of_pos hα).le
  have hH : 0 ≤ H := (Real.Gamma_pos_of_pos (by dsimp [α]; linarith)).le
  have hK : 0 ≤ K := Real.rpow_nonneg hZ.le _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hf : Continuous (fun y : ℝ => mellinModeFactor Z ((σ : ℂ) + (y : ℂ) * I)) := by
    have hc : Continuous (fun y : ℝ => Complex.Gamma ((5 - ((σ : ℂ) + (y : ℂ) * I)) / 4)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      apply (Complex.continuousAt_Gamma _ ?_).comp (by fun_prop)
      intro m he
      have hh := congrArg Complex.re he
      rw [(mode_line_parts σ y).1, Complex.neg_re, Complex.natCast_re] at hh
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      change α = -(m : ℝ) at hh
      linarith
    have hp : Continuous (fun y : ℝ =>
        (Z : ℂ) ^ ((((σ : ℂ) + (y : ℂ) * I) - 1) / 4)) := by
      simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hZ.ne')]
      fun_prop
    unfold mellinModeFactor
    fun_prop
  unfold Complex.VerticalIntegrable
  refine ((integrable_inv_one_add_sq.const_mul C).mono' hf.aestronglyMeasurable ?_)
  filter_upwards with y
  let z : ℂ := (σ : ℂ) + (y : ℂ) * I
  let s : ℂ := (5 - z) / 4
  have hs₁ : s.re = α := (mode_line_parts σ y).1
  have hs₂ : s.im = -y / 4 := (mode_line_parts σ y).2
  have hs : 0 < s.re := hs₁ ▸ hα
  have hpow : ‖(Z : ℂ) ^ ((z - 1) / 4)‖ = K := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
    congr 1
    dsimp [z]
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    simp
  have hz : ‖1 + z‖ ≤ |1+σ| + |y| := by
    rw [show 1 + z = ((1 + σ : ℝ) : ℂ) + (y : ℂ) * I by dsimp [z]; push_cast; ring]
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using
      norm_add_le (((1 + σ : ℝ) : ℂ)) ((y : ℂ) * I)
  have he : ‖mellinModeFactor Z z‖ = ‖1 + z‖ * ‖Complex.Gamma s‖ * K / 8 := by
    simp only [mellinModeFactor, norm_mul, norm_div, norm_neg, hpow]
    norm_num
    change ‖1 + z‖ / 8 * ‖Complex.Gamma s‖ * K = _
    ring
  change ‖mellinModeFactor Z z‖ ≤ C * (1 + y ^ 2)⁻¹
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hGN : ‖Complex.Gamma s‖ ≤ G := by simpa [hs₁, G] using norm_Gamma_le_real_Gamma hs
  have hGN3 : |y| ^ 3 * ‖Complex.Gamma s‖ ≤ 64 * H := by
    have h := abs_im_pow_mul_norm_Gamma_le 3 hs
    rw [hs₁, hs₂, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), div_pow] at h
    dsimp [H]
    norm_num at h
    linarith
  have hcore : ‖1 + z‖ * ‖Complex.Gamma s‖ * (1 + y ^ 2) ≤ 2 * L * (G + 64 * H) := by
    by_cases hy : |y| ≤ 1
    · have hq : 1 + y ^ 2 ≤ 2 := by rw [hsq]; nlinarith [abs_nonneg y]
      have hlinear : ‖1 + z‖ ≤ L := hz.trans (add_le_add_right hy _)
      calc
        _ ≤ L * G * 2 := by
          gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hL hH]
    · have hy' : 1 ≤ |y| := le_of_lt (lt_of_not_ge hy)
      have hlinear : ‖1 + z‖ ≤ L * |y| := by
        calc
          _ ≤ |1+σ| + |y| := hz
          _ ≤ _ := by dsimp [L]; nlinarith [mul_nonneg (abs_nonneg (1+σ)) (sub_nonneg.mpr hy')]
      have hq : 1 + y ^ 2 ≤ 2 * |y| ^ 2 := by rw [hsq]; nlinarith
      calc
        _ ≤ (L * |y|) * ‖Complex.Gamma s‖ * (2 * |y| ^ 2) := by gcongr
        _ = 2 * L * (|y| ^ 3 * ‖Complex.Gamma s‖) := by ring
        _ ≤ 2 * L * (64 * H) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hL hG]
  dsimp [C]
  calc
    _ = (‖1 + z‖ * ‖Complex.Gamma s‖ * (1 + y ^ 2)) * K / 8 := by ring
    _ ≤ (2 * L * (G + 64 * H)) * K / 8 := by gcongr

theorem mellinInv_phiSummand_negLog {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hσ : σ < 5) (t : ℝ) :
    mellinInv σ (mellinModeFactor ((n : ℝ)^2 * Real.pi)) (Real.exp (-t)) =
      (W5.phiSummand n t : ℂ) :=
  mellinInv_phiSummand_negLog_of_vertical hn hσ t
    (mellinModeFactor_verticalIntegrable (by positivity) hσ)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinInv_phiSummand_negLog
