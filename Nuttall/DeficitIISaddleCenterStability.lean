import Nuttall.DeficitIIVerticalKernelStability
import Nuttall.DeficitIISaddleCenterCoefficient
import Mathlib.Tactic

namespace Nuttall.DeficitII

open MeasureTheory
open scoped Interval

noncomputable section

/-- The literal physical coefficient of Tempo §5.
All parameter envelopes are explicit.

The integral estimate is proved in D11a, not
assumed as an asymptotic hypothesis. -/
theorem tempoSaddleH_im_quadratic_error
    {a b u h R e C L : ℝ}
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hC : 0 ≤ C)
    (hL : 0 ≤ L)
    (hsmall : C * e ≤ 1 / 6)
    (hR : 1 ≤ R)
    (hgeom : a = u - h)
    (ha : |a| ≤ L * e ^ 3)
    (hu : |u - 1| ≤ C * e)
    (hh : |h - 1| ≤ C * e)
    (hb : |b - 2| ≤ C * e) :
    |(tempoSaddleH a b u h R e 0).im - e| ≤
      (6 * L + 19 * C) * e ^ 2 := by

  let r := Real.sqrt (2 * b)
  let J := ∫ s in (0 : ℝ)..1, verticalKernel u h b s
  let T := (2 / R) * (a / (a ^ 2 + b ^ 2))

  have hu0 : 0 < u := by
    linarith only [(abs_le.mp hu).1, hsmall]

  have hb1 : 1 ≤ b := by
    linarith only [(abs_le.mp hb).1, hsmall]

  have hb0 : 0 < b := by linarith

  have hR0 : 0 < R := by linarith

  -- D11a plus the exact integral from D10.
  have hJ : |J - 1 / 2| ≤ 6 * (C * e) := by
    have H :=
      tempoSaddle_verticalKernel_integral_stability
        (mul_nonneg hC he) hsmall hu hh hb
    rw [tempoSaddle_verticalKernel_integral_half] at H
    exact H

  -- Square-root prefactor.
  have hr0 : 0 ≤ r :=
    Real.sqrt_nonneg _

  have hrsq : r ^ 2 = 2 * b :=
    Real.sq_sqrt (by positivity)

  have hr3 : r ≤ 3 := by
    apply (sq_le_sq₀ hr0
      (by norm_num : (0 : ℝ) ≤ 3)).mp
    rw [hrsq]
    linarith only [(abs_le.mp hb).2, hsmall]

  have hrnear : |r - 2| ≤ C * e := by

    have hid :
        (r - 2) * (r + 2) =
          2 * (b - 2) := by
      nlinarith only [hrsq]

    have hp :
        |r - 2| * (r + 2) ≤ 2 * (C * e) := by
      calc
        _ = |(r - 2) * (r + 2)| := by
          rw [abs_mul,
            abs_of_nonneg (by linarith : 0 ≤ r + 2)]
        _ = |2 * (b - 2)| := by rw [hid]
        _ = 2 * |b - 2| := by
          rw [abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left hb (by norm_num)

    have hlo :
        |r - 2| * 2 ≤ |r - 2| * (r + 2) :=
      mul_le_mul_of_nonneg_left
        (by linarith) (abs_nonneg _)

    linarith only [hp, hlo]

  -- The rational contribution is cubic.
  have hden : 1 ≤ a ^ 2 + b ^ 2 := by
    have hb2 := pow_le_pow_left₀
      (by norm_num : (0 : ℝ) ≤ 1) hb1 2
    nlinarith only [hb2, sq_nonneg a]

  have hden0 : 0 < a ^ 2 + b ^ 2 := by
    linarith

  have hcoef : 2 / R ≤ (2 : ℝ) :=
    (div_le_iff₀ hR0).mpr (by linarith)

  have hquot :
      |a| / (a ^ 2 + b ^ 2) ≤ |a| := by
    apply (div_le_iff₀ hden0).mpr
    calc
      |a| = |a| * 1 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)

  have hT : |T| ≤ 2 * L * e ^ 3 := by
    dsimp only [T]
    rw [abs_mul,
      abs_of_nonneg
        (div_nonneg (by norm_num) hR0.le),
      abs_div, abs_of_pos hden0]
    calc
      _ ≤ 2 * (|a| / (a ^ 2 + b ^ 2)) :=
        mul_le_mul_of_nonneg_right hcoef
          (div_nonneg (abs_nonneg _) hden0.le)
      _ ≤ 2 * |a| :=
        mul_le_mul_of_nonneg_left hquot (by norm_num)
      _ ≤ 2 * (L * e ^ 3) :=
        mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = _ := by ring

  -- Exact physical formula from D10.
  have hExact :
      (tempoSaddleH a b u h R e 0).im =
        r * (T + e * J) :=
    tempoSaddleH_im_exact hu0 hb0 hgeom

  have hid :
      r * (T + e * J) - e =
        r * T + r * e * (J - 1 / 2) +
          (r - 2) * (e / 2) := by ring

  have h1 : |r * T| ≤ 6 * L * e ^ 3 := by
    rw [abs_mul, abs_of_nonneg hr0]
    calc
      _ ≤ 3 * (2 * L * e ^ 3) :=
        mul_le_mul hr3 hT (abs_nonneg _) (by norm_num)
      _ = _ := by ring

  have h2 :
      |r * e * (J - 1 / 2)| ≤ 18 * C * e ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hr0 he)]
    calc
      _ ≤ (3 * e) * (6 * (C * e)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hr3 he)
          hJ (abs_nonneg _) (by positivity)
      _ = _ := by ring

  have h3 :
      |(r - 2) * (e / 2)| ≤ (C / 2) * e ^ 2 := by
    rw [abs_mul,
      abs_of_nonneg (div_nonneg he (by norm_num))]
    calc
      _ ≤ (C * e) * (e / 2) :=
        mul_le_mul_of_nonneg_right hrnear
          (div_nonneg he (by norm_num))
      _ = _ := by ring

  have he3 : e ^ 3 ≤ e ^ 2 := by
    calc
      e ^ 3 = e ^ 2 * e := by ring
      _ ≤ e ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left he1 (sq_nonneg _)
      _ = e ^ 2 := mul_one _

  have hL3 :
      6 * L * e ^ 3 ≤ 6 * L * e ^ 2 :=
    mul_le_mul_of_nonneg_left he3 (by positivity)

  rw [hExact, hid]

  calc
    _ ≤
        |r * T + r * e * (J - 1 / 2)| +
          |(r - 2) * (e / 2)| :=
      abs_add_le _ _
    _ ≤
        (|r * T| + |r * e * (J - 1 / 2)|) +
          |(r - 2) * (e / 2)| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤
        (6 * L * e ^ 3 + 18 * C * e ^ 2) +
          (C / 2) * e ^ 2 :=
      add_le_add (add_le_add h1 h2) h3
    _ ≤ (6 * L + 19 * C) * e ^ 2 := by
      linarith only
        [hL3, mul_nonneg hC (sq_nonneg e)]

end

end Nuttall.DeficitII
