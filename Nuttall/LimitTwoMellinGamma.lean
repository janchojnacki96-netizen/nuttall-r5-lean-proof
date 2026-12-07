import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Fixed-order vertical-line bounds and the tail multiplier used in §11.
These estimates use Euler's integral and recurrence, not sector Stirling. -/

namespace Nuttall.LimitTwo

open Complex MeasureTheory Set

theorem norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- This avoids a division by the imaginary part and is valid even on the real axis. -/
theorem abs_im_pow_mul_norm_Gamma_le (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    |s.im| ^ N * ‖Complex.Gamma s‖ ≤ Real.Gamma (s.re + N) := by
  induction N generalizing s with
  | zero => simpa using norm_Gamma_le_real_Gamma hs
  | succ N ih =>
    have hpos : 0 < (s + 1).re := by simp; linarith
    have h0 : s ≠ 0 := by
      intro h
      simp [h] at hs
    have hrec : |s.im| * ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + 1)‖ := by
      rw [Complex.Gamma_add_one s h0, norm_mul]
      exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm s) (norm_nonneg _)
    calc
      |s.im| ^ (N + 1) * ‖Complex.Gamma s‖ =
          |s.im| ^ N * (|s.im| * ‖Complex.Gamma s‖) := by rw [pow_succ, mul_assoc]
      _ ≤ |s.im| ^ N * ‖Complex.Gamma (s + 1)‖ :=
          mul_le_mul_of_nonneg_left hrec (pow_nonneg (abs_nonneg _) _)
      _ ≤ Real.Gamma ((s + 1).re + N) := by simpa using ih hpos
      _ = Real.Gamma (s.re + (N + 1 : ℕ)) := by push_cast; simp; ring_nf

theorem norm_Gamma_le_vertical (N : ℕ) {s : ℂ} (hs : 0 < s.re) (hτ : s.im ≠ 0) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma (s.re + N) / |s.im| ^ N := by
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr hτ) N), mul_comm]
  exact abs_im_pow_mul_norm_Gamma_le N hs

theorem mellin_tail_exp_multiplier {z : ℂ} (hz : z.re < 0) :
    (∫ v : ℝ in Ioi 0, Complex.exp (z * v)) = -z⁻¹ := by
  rw [integral_exp_mul_complex_Ioi hz]
  simp [div_eq_mul_inv]

/-- Gamma recurrence gives the exact coefficient after substituting
X = π n² exp(4t) in the individual transform of Φ. -/
theorem mellin_mode_gamma_factor {z : ℂ} (hz : z.re < 5) (Z : ℝ) :
    (Z : ℂ) ^ ((z - 1) / 4) *
      (2 * Complex.Gamma ((5 - z) / 4 + 1) - 3 * Complex.Gamma ((5 - z) / 4)) / 4 =
      -(1 + z) / 8 * Complex.Gamma ((5 - z) / 4) * (Z : ℂ) ^ ((z - 1) / 4) := by
  have h : (5 - z) / 4 ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.mpr ?_) (by norm_num)
    intro e
    have he := congrArg Complex.re e
    simp at he
    linarith
  rw [Complex.Gamma_add_one _ h]
  ring

/-- The kernel's signed polynomial factor under the gamma integral. -/
theorem mellin_mode_gamma_integral {z : ℂ} (hz : z.re < 5) (Z : ℝ) :
    let s := (5 - z) / 4
    (Z : ℂ) ^ ((z - 1) / 4) *
      (∫ x : ℝ in Ioi 0, (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) *
        (2 * (x : ℂ) - 3)) / 4 =
      -(1 + z) / 8 * Complex.Gamma ((5 - z) / 4) * (Z : ℂ) ^ ((z - 1) / 4) := by
  let s : ℂ := (5 - z) / 4
  have hs : 0 < s.re := by
    change 0 < ((5 - z) / (4 : ℂ)).re
    have hh : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [hh, Complex.div_ofReal_re, Complex.sub_re]
    norm_num
    exact hz
  have hs' : 0 < (s + 1).re := by simp; linarith
  have hsplit :
      (∫ x : ℝ in Ioi 0, (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) *
        (2 * (x : ℂ) - 3)) =
      (∫ x : ℝ in Ioi 0, 2 * ((Real.exp (-x) : ℂ) * (x : ℂ) ^ (s + 1 - 1)) -
        3 * ((Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    rw [show s + 1 - 1 = (s - 1) + 1 by ring, Complex.cpow_add _ _ hx',
      Complex.cpow_one]
    ring
  dsimp only
  change (Z : ℂ) ^ ((z - 1) / 4) * _ / 4 = _
  rw [hsplit, integral_sub ((Complex.GammaIntegral_convergent hs').const_mul 2)
      ((Complex.GammaIntegral_convergent hs).const_mul 3), integral_const_mul,
      integral_const_mul, ← Complex.GammaIntegral, ← Complex.GammaIntegral,
      ← Complex.Gamma_eq_integral hs', ← Complex.Gamma_eq_integral hs]
  exact mellin_mode_gamma_factor hz Z

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.norm_Gamma_le_vertical
#print axioms Nuttall.LimitTwo.mellin_tail_exp_multiplier
#print axioms Nuttall.LimitTwo.mellin_mode_gamma_factor
#print axioms Nuttall.LimitTwo.mellin_mode_gamma_integral
