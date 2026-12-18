import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitII

noncomputable section

/-- Exact cubic residual obtained from the
regular saddle equation. -/
theorem tempoSaddle_cubic_residual
    (H : ℂ → ℂ) {z : ℂ}
    {B e K M : ℝ}
    (he : 0 ≤ e)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ K * e)
    (hlocal :
      ‖H (z ^ 2) - H 0‖ ≤ M * ‖z ^ 2‖)
    (heq :
      z * H (z ^ 2) = ((B * e : ℝ) : ℂ)) :
    ‖z * H 0 - ((B * e : ℝ) : ℂ)‖ ≤
      M * K ^ 3 * e ^ 3 := by

  have hid :
      z * H 0 - ((B * e : ℝ) : ℂ) =
        z * (H 0 - H (z ^ 2)) := by
    rw [← heq]
    ring

  have hs :
      ‖z‖ ^ 2 ≤ (K * e) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2

  have hh :
      ‖H 0 - H (z ^ 2)‖ ≤
        M * (K * e) ^ 2 := by
    rw [norm_sub_rev]
    rw [norm_pow] at hlocal
    exact hlocal.trans
      (mul_le_mul_of_nonneg_left hs hM)

  rw [hid, norm_mul]

  calc
    _ ≤ (K * e) * (M * (K * e) ^ 2) :=
      mul_le_mul hz hh
        (norm_nonneg _) (mul_nonneg hK he)
    _ = _ := by ring

/-- First saddle expansion with an explicit
cubic error constant. -/
theorem tempoSaddle_cubic_expansion
    (H : ℂ → ℂ) {z : ℂ}
    {B e K M m : ℝ}
    (he : 0 ≤ e)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hm : 0 < m)
    (h0 : m ≤ ‖H 0‖)
    (hz : ‖z‖ ≤ K * e)
    (hlocal :
      ‖H (z ^ 2) - H 0‖ ≤ M * ‖z ^ 2‖)
    (heq :
      z * H (z ^ 2) = ((B * e : ℝ) : ℂ)) :
    ‖z - ((B * e : ℝ) : ℂ) / H 0‖ ≤
      (M * K ^ 3 / m) * e ^ 3 := by

  have hres :=
    tempoSaddle_cubic_residual
      H he hK hM hz hlocal heq

  have hp : 0 < ‖H 0‖ := hm.trans_le h0
  have hn : H 0 ≠ 0 := norm_pos_iff.mp hp

  have hid :
      z - ((B * e : ℝ) : ℂ) / H 0 =
        (z * H 0 - ((B * e : ℝ) : ℂ)) /
          H 0 := by
    field_simp [hn] <;> ring

  rw [hid, norm_div]

  calc
    _ ≤ (M * K ^ 3 * e ^ 3) / ‖H 0‖ :=
      div_le_div_of_nonneg_right hres hp.le
    _ ≤ (M * K ^ 3 * e ^ 3) / m :=
      div_le_div_of_nonneg_left
        (by positivity) hm h0
    _ = _ := by ring

/-- Elementary absolute-value product bound. -/
private theorem saddle_abs_mul_bound
    {x y U V : ℝ}
    (hx : |x| ≤ U)
    (hy : |y| ≤ V) :
    |x * y| ≤ U * V := by
  rw [abs_mul]
  exact mul_le_mul hx hy
    (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Elementary absolute-value subtraction bound. -/
private theorem saddle_abs_sub_bound
    {x y U V : ℝ}
    (hx : |x| ≤ U)
    (hy : |y| ≤ V) :
    |x - y| ≤ U + V := by
  calc
    |x - y| = |x + (-y)| := by
      rw [sub_eq_add_neg]
    _ ≤ |x| + |-y| := abs_add_le _ _
    _ ≤ U + V := by
      rw [abs_neg]
      exact add_le_add hx hy

/-- Explicit fourth-order imaginary-error constant. -/
def tempoSaddleImagBudget
    (B K P C D : ℝ) : ℝ :=
  let L := P + K * C
  let J := P + L * C + L + K * D
  2 * K * J + 2 * B * L

/-- Derive the imaginary cubic coefficient from
the regular equation and the center multiplier.

No expansion of z.im or of the inverse
multiplier is assumed. -/
theorem tempoSaddle_im_square_of_residual
    {z h : ℂ}
    {B e K P C D : ℝ}
    (hB : 0 ≤ B)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hK : 0 ≤ K)
    (hP : 0 ≤ P)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hz : ‖z‖ ≤ K * e)
    (hnear : ‖h - 1‖ ≤ C * e)
    (him : |h.im - e| ≤ D * e ^ 2)
    (hres :
      ‖z * h - ((B * e : ℝ) : ℂ)‖ ≤
        P * e ^ 3) :
    |(z ^ 2).im + 2 * B ^ 2 * e ^ 3| ≤
      tempoSaddleImagBudget B K P C D *
        e ^ 4 := by

  let L : ℝ := P + K * C
  let J : ℝ := P + L * C + L + K * D

  change
    |(z ^ 2).im + 2 * B ^ 2 * e ^ 3| ≤
      (2 * K * J + 2 * B * L) * e ^ 4

  have he3 : e ^ 3 ≤ e ^ 2 := by
    calc
      e ^ 3 = e ^ 2 * e := by ring
      _ ≤ e ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left he1
          (sq_nonneg e)
      _ = e ^ 2 := mul_one _

  -- First obtain z = B*e + O(e²).
  have hlinear :
      ‖z - ((B * e : ℝ) : ℂ)‖ ≤
        L * e ^ 2 := by

    have hid :
        z - ((B * e : ℝ) : ℂ) =
          (z * h - ((B * e : ℝ) : ℂ)) -
            z * (h - 1) := by ring

    rw [hid]

    calc
      _ ≤
          ‖z * h - ((B * e : ℝ) : ℂ)‖ +
            ‖z * (h - 1)‖ :=
        norm_sub_le _ _
      _ ≤ P * e ^ 3 + (K * e) * (C * e) := by
        apply add_le_add hres
        rw [norm_mul]
        exact mul_le_mul hz hnear
          (norm_nonneg _) (mul_nonneg hK he)
      _ ≤ P * e ^ 2 + (K * e) * (C * e) :=
        add_le_add_left
          (mul_le_mul_of_nonneg_left he3 hP) _
      _ = L * e ^ 2 := by
        dsimp only [L]
        ring

  have hzr :
      |z.re - B * e| ≤ L * e ^ 2 := by
    have hh :=
      (Complex.abs_re_le_norm
        (z - ((B * e : ℝ) : ℂ))).trans hlinear
    simpa only [Complex.sub_re,
      Complex.ofReal_re] using hh

  have hzi :
      |z.im| ≤ L * e ^ 2 := by
    have hh :=
      (Complex.abs_im_le_norm
        (z - ((B * e : ℝ) : ℂ))).trans hlinear
    simpa only [Complex.sub_im,
      Complex.ofReal_im, sub_zero] using hh

  have hhr :
      |h.re - 1| ≤ C * e := by
    have hh :=
      (Complex.abs_re_le_norm
        (h - 1)).trans hnear
    simpa only [Complex.sub_re,
      Complex.one_re] using hh

  have hzr0 : |z.re| ≤ K * e :=
    (Complex.abs_re_le_norm z).trans hz

  have hri :
      |(z * h).im| ≤ P * e ^ 3 := by
    have hh :=
      (Complex.abs_im_le_norm
        (z * h - ((B * e : ℝ) : ℂ))).trans hres
    simpa only [Complex.sub_im,
      Complex.ofReal_im, sub_zero] using hh

  -- Recover the second-order imaginary part.
  have heabs : |e| ≤ e := by
    rw [abs_of_nonneg he]

  have hprod1 :=
    saddle_abs_mul_bound hzi hhr

  have hprod2 :=
    saddle_abs_mul_bound hzr heabs

  have hprod3 :=
    saddle_abs_mul_bound hzr0 him

  have hid :
      z.im + B * e ^ 2 =
        (z * h).im -
          z.im * (h.re - 1) -
          (z.re - B * e) * e -
          z.re * (h.im - e) := by
    rw [Complex.mul_im]
    ring

  have hzi2 :
      |z.im + B * e ^ 2| ≤
        J * e ^ 3 := by

    rw [hid]

    calc
      _ ≤
          ((P * e ^ 3 +
            (L * e ^ 2) * (C * e)) +
              (L * e ^ 2) * e) +
                (K * e) * (D * e ^ 2) :=
        saddle_abs_sub_bound
          (saddle_abs_sub_bound
            (saddle_abs_sub_bound hri hprod1)
            hprod2)
          hprod3
      _ = J * e ^ 3 := by
        dsimp only [J]
        ring

  -- Multiply the real and imaginary expansions.
  have hBe :
      |B * e ^ 2| ≤ B * e ^ 2 := by
    rw [abs_of_nonneg
      (mul_nonneg hB (sq_nonneg e))]

  have hp1 :=
    saddle_abs_mul_bound hzr0 hzi2

  have hp2 :=
    saddle_abs_mul_bound hBe hzr

  have hfinal :
      (z ^ 2).im + 2 * B ^ 2 * e ^ 3 =
        2 * (z.re * (z.im + B * e ^ 2) -
          (B * e ^ 2) * (z.re - B * e)) := by
    rw [pow_two, Complex.mul_im]
    ring

  rw [hfinal, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

  calc
    _ ≤ 2 * ((K * e) * (J * e ^ 3) +
          (B * e ^ 2) * (L * e ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (saddle_abs_sub_bound hp1 hp2)
        (by norm_num)
    _ = _ := by ring

/-- The fourth-order error follows directly from
the original saddle equation, with P = M*K³. -/
theorem tempoSaddle_im_square_expansion
    (H : ℂ → ℂ) {z : ℂ}
    {B e K M C D : ℝ}
    (hB : 0 ≤ B)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hz : ‖z‖ ≤ K * e)
    (hlocal :
      ‖H (z ^ 2) - H 0‖ ≤
        M * ‖z ^ 2‖)
    (hnear : ‖H 0 - 1‖ ≤ C * e)
    (him : |(H 0).im - e| ≤ D * e ^ 2)
    (heq :
      z * H (z ^ 2) = ((B * e : ℝ) : ℂ)) :
    |(z ^ 2).im + 2 * B ^ 2 * e ^ 3| ≤
      tempoSaddleImagBudget
        B K (M * K ^ 3) C D * e ^ 4 := by

  have hres :=
    tempoSaddle_cubic_residual
      H he hK hM hz hlocal heq

  exact tempoSaddle_im_square_of_residual
    hB he he1 hK
    (mul_nonneg hM (pow_nonneg hK 3))
    hC hD hz hnear him hres

/-- The saddle lies strictly to the right of the
vertical line through A.

The conclusion concerns Re(w*-A), not Re(w*)
without an additional bound on Re(A). -/
theorem tempoSaddle_right_displacement
    {A z : ℂ} {B e E : ℝ}
    (hB : 0 < B)
    (he : 0 < e)
    (hsmall : E * e ≤ B ^ 2)
    (him :
      |(z ^ 2).im + 2 * B ^ 2 * e ^ 3| ≤
        E * e ^ 4) :
    B ^ 2 * e ^ 3 ≤
      (A + Complex.I * z ^ 2 - A).re ∧
    0 < (A + Complex.I * z ^ 2 - A).re := by

  have hR :
      (A + Complex.I * z ^ 2 - A).re =
        -(z ^ 2).im := by
    rw [show A + Complex.I * z ^ 2 - A =
      Complex.I * z ^ 2 by ring,
      Complex.I_mul_re]

  have herr :
      E * e ^ 4 ≤ B ^ 2 * e ^ 3 := by
    calc
      E * e ^ 4 = (E * e) * e ^ 3 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hsmall
          (pow_nonneg he.le 3)

  have hhi := (abs_le.mp him).2

  have hpos : 0 < B ^ 2 * e ^ 3 :=
    mul_pos (pow_pos hB 2) (pow_pos he 3)

  rw [hR]

  constructor <;> linarith only [hhi, herr, hpos]

end

end Nuttall.DeficitII
