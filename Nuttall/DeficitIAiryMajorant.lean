import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Majorant

open MeasureTheory

noncomputable section

def line (u t : ℝ) : ℂ :=
  (u : ℂ) + (t : ℂ) * Complex.I

def phase (z : ℂ) (u t : ℝ) : ℂ :=
  ((1 / 3 : ℝ) : ℂ) * (line u t)^3 -
    z * line u t

def kernel (z : ℂ) (u t : ℝ) : ℂ :=
  Complex.exp (phase z u t)

def C (m M L : ℝ) : ℝ :=
  M^3 / 3 + M * L + L^2 / (2 * m)

def gaussian (m M L t : ℝ) : ℝ :=
  Real.exp (C m M L) *
    Real.exp (-(m / 2) * t^2)

theorem young_bound (m L t : ℝ)
    (hm : 0 < m) :
    L * abs t ≤ (m / 2) * t^2 + L^2 / (2 * m) := by
  have hm2 : 0 < 2 * m := by positivity
  have h :
      L * abs t - (m / 2) * t^2 ≤
        L^2 / (2 * m) := by
    apply (le_div_iff₀ hm2).2
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      nlinarith only [sq_nonneg (m * t - L)]
    · rw [abs_of_nonpos ht]
      nlinarith only [sq_nonneg (m * t + L)]
  linarith only [h]

theorem phase_re (z : ℂ) (u t : ℝ) :
    (phase z u t).re =
      u^3 / 3 - u * t^2 - u * z.re + t * z.im := by
  simp [phase, line, pow_succ,
    Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im,
    Complex.sub_re] <;> ring

theorem kernel_bound
    (z : ℂ) (m M L u t : ℝ)
    (hm : 0 < m)
    (hmu : m ≤ u)
    (huM : u ≤ M)
    (hz : ‖z‖ ≤ L) :
    ‖kernel z u t‖ ≤ gaussian m M L t := by
  have hu : 0 ≤ u := hm.le.trans hmu
  have hL : 0 ≤ L := (norm_nonneg z).trans hz
  have hr : -L ≤ z.re :=
    (abs_le.mp
      ((Complex.abs_re_le_norm z).trans hz)).1
  have hi : abs (z.im) ≤ L :=
    (Complex.abs_im_le_norm z).trans hz
  have hcub : u^3 ≤ M^3 :=
    pow_le_pow_left₀ hu huM 3
  have hquad : m * t^2 ≤ u * t^2 :=
    mul_le_mul_of_nonneg_right hmu (sq_nonneg t)
  have hr' : -u * z.re ≤ M * L := calc
    -u * z.re = u * (-z.re) := by ring
    _ ≤ u * L :=
      mul_le_mul_of_nonneg_left (by linarith) hu
    _ ≤ M * L :=
      mul_le_mul_of_nonneg_right huM hL
  have hi' : t * z.im ≤ L * abs t := calc
    t * z.im ≤ abs (t * z.im) := le_abs_self _
    _ = abs t * abs (z.im) := _root_.abs_mul _ _
    _ ≤ abs t * L :=
      mul_le_mul_of_nonneg_left hi (abs_nonneg t)
    _ = L * abs t := mul_comm _ _
  rw [kernel, Complex.norm_exp, phase_re,
    gaussian, ← Real.exp_add, C]
  apply Real.exp_le_exp.mpr
  nlinarith only [
    hcub, hquad, hr', hi', young_bound m L t hm]

theorem gaussian_integrable
    (m M L : ℝ) (hm : 0 < m) :
    Integrable (gaussian m M L) := by
  unfold gaussian
  exact
    (integrable_exp_neg_mul_sq
      (show 0 < m / 2 by positivity)).const_mul _

end

end Nuttall.DeficitI.Airy.Majorant


