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

theorem continuous_mellinModeFactor_on_line {Z σ : ℝ} (hZ : 0 < Z) (hσ : σ < 5) :
    Continuous (fun y : ℝ => mellinModeFactor Z ((σ : ℂ) + (y : ℂ) * I)) := by
  let α : ℝ := (5 - σ) / 4
  have hα : 0 < α := by dsimp [α]; linarith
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

/-- The continuous choice of vertical majorant on any compact real
band below the Mellin-mode Gamma poles. -/
noncomputable def mellinModeVerticalPowConst (σ : ℝ) (k : ℕ) : ℝ :=
  let α : ℝ := (5 - σ)/4
  2*(|σ|+1)^k*(|1+σ|+1)*(Real.Gamma α+4^(k+3)*Real.Gamma (α+(k+3:ℕ)))/8

/-- Any fixed nonnegative power on a fixed vertical line has an
integrable majorant, uniform in the positive mode coordinate Z
after displaying its real Mellin scaling factor. -/
theorem mellinModeFactor_vertical_pow_bound_explicit {σ : ℝ} (hσ : σ < 5) (k : ℕ) :
    0 ≤ mellinModeVerticalPowConst σ k ∧ ∀ Z > (0:ℝ), ∀ y : ℝ,
      let z : ℂ := σ+(y:ℂ)*I
      ‖z^k*mellinModeFactor Z z‖ ≤ mellinModeVerticalPowConst σ k*Z^((σ-1)/4)*(1+y^2)⁻¹ := by
  let α : ℝ := (5 - σ) / 4
  let G : ℝ := Real.Gamma α
  let H : ℝ := Real.Gamma (α + (k+3:ℕ))
  let L : ℝ := |1 + σ| + 1
  let U : ℝ := |σ|+1
  let C : ℝ := 2*U^k*L*(G+4^(k+3)*H)/8
  have hα : 0 < α := by dsimp [α]; linarith
  have hG : 0 ≤ G := (Real.Gamma_pos_of_pos hα).le
  have hH : 0 ≤ H := (Real.Gamma_pos_of_pos (lt_of_lt_of_le hα (le_add_of_nonneg_right (Nat.cast_nonneg _)))).le
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  change 0 ≤ C ∧ _
  refine ⟨by unfold C; positivity,?_⟩
  intro Z hZ y
  let K : ℝ := Z^((σ-1)/4)
  have hK : 0 ≤ K := Real.rpow_nonneg hZ.le _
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
  have hNorm : ‖z‖ ≤ |σ|+|y| := by
    simpa only [z,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using
      norm_add_le (σ:ℂ) ((y:ℂ)*I)
  change ‖z^k*mellinModeFactor Z z‖ ≤ C*K*(1+y^2)⁻¹
  rw [norm_mul,norm_pow,he, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hsq : y^2 = |y|^2 := (sq_abs y).symm
  have hGN : ‖Complex.Gamma s‖ ≤ G := by simpa [hs₁,G] using norm_Gamma_le_real_Gamma hs
  have hGNk : |y|^(k+3)*‖Complex.Gamma s‖ ≤ 4^(k+3)*H := by
    have h := abs_im_pow_mul_norm_Gamma_le (k+3) hs
    rw [hs₁,hs₂,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),div_pow] at h
    rw [div_mul_eq_mul_div] at h
    simpa only [H,mul_comm] using (div_le_iff₀ (by positivity : 0 < (4:ℝ)^(k+3))).mp h
  have hCore : ‖z‖^k*‖1+z‖*‖Complex.Gamma s‖*(1+y^2) ≤
      2*U^k*L*(G+4^(k+3)*H) := by
    by_cases hy : |y|≤1
    · have hq : 1+y^2 ≤ 2 := by rw [hsq]; nlinarith [abs_nonneg y]
      have hz' : ‖1+z‖ ≤ L := hz.trans (add_le_add_right hy _)
      have hNorm' : ‖z‖ ≤ U := hNorm.trans (add_le_add_right hy _)
      calc
        _ ≤ U^k*L*G*2 := by gcongr
        _ = 2*U^k*L*G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · have hy' : 1 ≤ |y| := le_of_lt (lt_of_not_ge hy)
      have hz' : ‖1+z‖ ≤ L*|y| := hz.trans (by
        dsimp [L]; nlinarith [mul_nonneg (abs_nonneg (1+σ)) (sub_nonneg.mpr hy')])
      have hNorm' : ‖z‖ ≤ U*|y| := hNorm.trans (by
        dsimp [U]; nlinarith [mul_nonneg (abs_nonneg σ) (sub_nonneg.mpr hy')])
      have hq : 1+y^2 ≤ 2*|y|^2 := by rw [hsq]; nlinarith
      calc
        _ ≤ (U*|y|)^k*(L*|y|)*‖Complex.Gamma s‖*(2*|y|^2) := by gcongr
        _ = 2*U^k*L*(|y|^(k+3)*‖Complex.Gamma s‖) := by rw [mul_pow,pow_add]; ring
        _ ≤ 2*U^k*L*(4^(k+3)*H) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hG) (by positivity)
  calc
    _ = (‖z‖^k*‖1+z‖*‖Complex.Gamma s‖*(1+y^2))*K/8 := by ring
    _ ≤ (2*U^k*L*(G+4^(k+3)*H))*K/8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCore hK) (by norm_num)
    _ = _ := by unfold C; ring

/-- Legacy fixed-line interface with an existential constant. -/
theorem mellinModeFactor_vertical_pow_bound {σ : ℝ} (hσ : σ < 5) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z > (0:ℝ), ∀ y : ℝ,
      let z : ℂ := σ+(y:ℂ)*I
      ‖z^k*mellinModeFactor Z z‖ ≤ C*Z^((σ-1)/4)*(1+y^2)⁻¹ := by
  exact ⟨_,(mellinModeFactor_vertical_pow_bound_explicit hσ k).1,
    (mellinModeFactor_vertical_pow_bound_explicit hσ k).2⟩

/-- Both ordinary inversion and dominated differentiation can use
this integrability at every nonnegative polynomial degree. -/
theorem mellinModeFactor_vertical_pow_integrable {Z σ : ℝ} (hZ : 0 < Z) (hσ : σ < 5)
    (k : ℕ) : Complex.VerticalIntegrable (fun z => z^k*mellinModeFactor Z z) σ := by
  obtain ⟨C,hC,H⟩ := mellinModeFactor_vertical_pow_bound hσ k
  have hF := continuous_mellinModeFactor_on_line hZ hσ
  have hL : Continuous (fun y : ℝ => (σ:ℂ)+(y:ℂ)*I) := by fun_prop
  unfold Complex.VerticalIntegrable
  exact (integrable_inv_one_add_sq.const_mul (C*Z^((σ-1)/4))).mono'
    ((hL.pow k).mul hF).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => H Z hZ y)

theorem mellinModeFactor_verticalIntegrable {Z σ : ℝ} (hZ : 0 < Z) (hσ : σ < 5) :
    Complex.VerticalIntegrable (mellinModeFactor Z) σ := by
  simpa only [pow_zero,one_mul] using mellinModeFactor_vertical_pow_integrable hZ hσ 0

theorem mellinInv_phiSummand_negLog {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hσ : σ < 5) (t : ℝ) :
    mellinInv σ (mellinModeFactor ((n : ℝ)^2 * Real.pi)) (Real.exp (-t)) =
      (W5.phiSummand n t : ℂ) :=
  mellinInv_phiSummand_negLog_of_vertical hn hσ t
    (mellinModeFactor_verticalIntegrable (by positivity) hσ)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinInv_phiSummand_negLog

#print axioms Nuttall.LimitTwo.mellinModeFactor_vertical_pow_bound
